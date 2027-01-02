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

public import ThinPart.LevelTheory.Ultra
public import TauCeti.RingTheory.Nilpotent.Log
public import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov

@[expose] public section

set_option linter.all false

/-!
# Root groups through unipotent automorphisms

In large characteristic every nontrivial unipotent automorphism `u` of a semisimple bracket
lies on a one-parameter group `s ↦ exp (s log u)` of unipotent automorphisms, which a product
of unipotent automorphisms conjugates to its square multiples. Adapted from
an earlier Lean development on super-approximation from the same proof search.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Loc

open Finset Matrix Filter ThinPart
open LieArith (adL ad_mulVec br_swap ad_br mul_ad_of_preserves preserves_mul ad_smul ad_add
  br_add_right br_smul_right SBr LieOf commOp)

noncomputable section

section Trunc
variable {D : ℕ} {R : Type} [Field R]

/-- The truncated exponential. -/
def ex (x : Mat D R) : Mat D R := ∑ i ∈ range D, ((i.factorial : R)⁻¹) • x ^ i

/-- The truncated logarithm. -/
def lg (u : Mat D R) : Mat D R := ∑ i ∈ range D, ((-1 : R) ^ (i + 1) / i) • (u - 1) ^ i

/-- The one-parameter group through `u`. -/
def line (u : Mat D R) (s : R) : Mat D R := ex (s • lg u)

/-- Unipotent automorphisms. -/
def Unip (c : Bracket D R) (u : Mat D R) : Prop := PreservesBracket c u ∧ (u - 1) ^ D = 0

/-- The product of a fixed number of matrices. -/
def prod5 (g : Fin 5 → Mat D R) : Mat D R := g 0 * g 1 * g 2 * g 3 * g 4

/-- `u` lies on a root group scaled by squares. -/
def RootAt (c : Bracket D R) (u : Mat D R) : Prop :=
  line u 1 = u ∧ (∀ s, Unip c (line u s)) ∧ (∀ s s', line u (s + s') = line u s * line u s') ∧
    ∀ t : R, t ≠ 0 → ∃ g : Fin 5 → Mat D R, (∀ i, Unip c (g i)) ∧
      ∀ s, prod5 g * line u s = line u (t ^ 2 * s) * prod5 g

theorem pow_D {x : Mat D R} (hx : IsNilpotent x) : x ^ D = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hx
  have h2 : x.charpoly = Polynomial.X ^ Fintype.card (Fin D) := sub_eq_zero.mp h.eq_zero
  have h3 := Matrix.aeval_self_charpoly x
  rwa [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h3

theorem one_add_pow_p {p : ℕ} [Fact p.Prime] [CharP R p] (x : Mat D R) :
    (1 + x) ^ p = 1 + x ^ p := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact Subsingleton.elim _ _
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  rw [add_pow_char_of_commute p (Commute.one_left x), one_pow]

/-- Elements of order dividing `p` are unipotent. -/
theorem nil_of_pow_p {p : ℕ} [Fact p.Prime] [CharP R p] {u : Mat D R} (h : u ^ p = 1) :
    (u - 1) ^ D = 0 := by
  have := one_add_pow_p (p := p) (u - 1)
  rw [add_sub_cancel, h, left_eq_add] at this
  exact pow_D ⟨_, this⟩

theorem pow_p_of_nil {p : ℕ} [Fact p.Prime] [CharP R p] (hD : D ≤ p) {u : Mat D R}
    (h : (u - 1) ^ D = 0) : u ^ p = 1 := by
  have := one_add_pow_p (p := p) (u - 1)
  rwa [add_sub_cancel, pow_eq_zero_of_le hD h, add_zero] at this

end Trunc

section Char0
variable {D : ℕ} {K : Type} [Field K] [CharZero K]

theorem rat_smul' {V : Type} [AddCommGroup V] [Module K V] [Module ℚ V] (q : ℚ) (y : V) :
    q • y = (q : K) • y := (Rat.cast_smul_eq_qsmul K q y).symm

theorem ex_eq {x : Mat D K} (hx : x ^ D = 0) : ex x = IsNilpotent.exp x := by
  rw [IsNilpotent.exp_eq_sum hx]
  exact sum_congr rfl fun i _ => by rw [rat_smul' (K := K)]; simp

theorem lg_eq {u : Mat D K} (hu : (u - 1) ^ D = 0) : lg u = IsNilpotent.log u := by
  rw [IsNilpotent.log_eq_sum hu]
  exact sum_congr rfl fun i _ => by rw [rat_smul' (K := K)]; simp

theorem lg_pow {u : Mat D K} (hu : (u - 1) ^ D = 0) : lg u ^ D = 0 := by
  rw [lg_eq hu]; exact IsNilpotent.pow_log_eq_zero hu

theorem ex_sub_pow {x : Mat D K} (hx : x ^ D = 0) : (ex x - 1) ^ D = 0 := by
  rw [ex_eq hx]; exact IsNilpotent.pow_exp_sub_one_eq_zero hx

theorem ex_lg {u : Mat D K} (hu : (u - 1) ^ D = 0) : ex (lg u) = u := by
  rw [ex_eq (lg_pow hu), lg_eq hu, IsNilpotent.exp_log ⟨_, hu⟩]

theorem smul_pow_D {x : Mat D K} (hx : x ^ D = 0) (t : K) : (t • x) ^ D = 0 := by
  rw [smul_pow, hx, smul_zero]

theorem ex_add {x y : Mat D K} (hc : Commute x y) (hx : x ^ D = 0) (hy : y ^ D = 0) :
    ex (x + y) = ex x * ex y := by
  rw [ex_eq hx, ex_eq hy, ex_eq (pow_D (hc.isNilpotent_add ⟨_, hx⟩ ⟨_, hy⟩)),
    IsNilpotent.exp_add_of_commute hc ⟨_, hx⟩ ⟨_, hy⟩]

theorem ex_intertwine {g x y : Mat D K} (h : g * x = y * g) : g * ex x = ex y * g := by
  have hp : ∀ i : ℕ, g * x ^ i = y ^ i * g := fun i => SemiconjBy.pow_right h i
  simp only [ex, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, hp]

theorem exp_end {V : Type} [AddCommGroup V] [Module K V] [Module ℚ V] {A : Module.End K V}
    {n : ℕ} (h : A ^ n = 0) : IsNilpotent.exp A = ∑ i ∈ range n, ((i.factorial : K)⁻¹) • A ^ i := by
  rw [IsNilpotent.exp_eq_sum h]
  exact sum_congr rfl fun i _ => by rw [rat_smul' (K := K)]; simp

theorem log_end {V : Type} [AddCommGroup V] [Module K V] [Module ℚ V] {A : Module.End K V}
    {n : ℕ} (h : (A - 1) ^ n = 0) :
    IsNilpotent.log A = ∑ i ∈ range n, ((-1 : K) ^ (i + 1) / i) • (A - 1) ^ i := by
  rw [IsNilpotent.log_eq_sum h]
  exact sum_congr rfl fun i _ => by rw [rat_smul' (K := K)]; simp

theorem log_intertwine {V W : Type} [AddCommGroup V] [Module K V] [Module ℚ V] [AddCommGroup W]
    [Module K W] [Module ℚ W] {A : Module.End K V} {B : Module.End K W} (hA : IsNilpotent (A - 1))
    (hB : IsNilpotent (B - 1)) (F : V →ₗ[K] W) (h : ∀ v, F (A v) = B (F v)) (v : V) :
    F (IsNilpotent.log A v) = IsNilpotent.log B (F v) := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
  rw [log_end (pow_eq_zero_of_le (Nat.le_add_right a b) ha),
    log_end (pow_eq_zero_of_le (Nat.le_add_left b a) hb)]
  have hp : ∀ i : ℕ, F (((A - 1) ^ i) v) = ((B - 1) ^ i) (F v) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; simp [h]
  simp [LinearMap.sum_apply, map_sum, hp]

theorem ex_mulVec_three {x : Mat D K} (hx : x ^ D = 0) {v : Vec D K}
    (h : x *ᵥ (x *ᵥ (x *ᵥ v)) = 0) : ex x *ᵥ v = v + x *ᵥ v + (1 / 2 : K) • (x *ᵥ (x *ᵥ v)) := by
  have h3 : (x ^ 3) *ᵥ v = 0 := by
    rwa [pow_succ, pow_succ, pow_one, ← mulVec_mulVec, ← mulVec_mulVec]
  have hD : toLinAlgEquiv' x ^ (D + 3) = 0 := by
    rw [← map_pow, pow_eq_zero_of_le (Nat.le_add_right D 3) hx, map_zero]
  have : ex x *ᵥ v = IsNilpotent.exp (toLinAlgEquiv' x) v := by
    rw [ex_eq hx, LieArith.exp_toLin ⟨_, hx⟩]; rfl
  rw [this, exp_end hD, LinearMap.sum_apply, ← sum_range_add_sum_Ico _ (Nat.le_add_left 3 D),
    sum_eq_zero (s := Ico 3 (D + 3)), add_zero]
  · simp [sum_range_succ, pow_two, mulVec_mulVec]
  · intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Ico.1 hi).1
    rw [LinearMap.smul_apply, ← map_pow, toLinAlgEquiv'_apply, pow_add, ← mulVec_mulVec, h3,
      mulVec_zero, smul_zero]

variable {c : Bracket D K} (hc : IsSemisimple c)

/-- The exponential of `ad x`. -/
def E (c : Bracket D K) (x : Vec D K) : Mat D K := ex (ad c x)

include hc in
theorem unip_E {x : Vec D K} (hx : ad c x ^ D = 0) (t : K) : Unip c (E c (t • x)) := by
  have h : ad c (t • x) ^ D = 0 := by rw [ad_smul]; exact smul_pow_D hx t
  exact ⟨by rw [E, ex_eq h]; exact LieArith.preserves_exp hc ⟨_, h⟩, ex_sub_pow h⟩

include hc in
/-- Unipotent automorphisms are exponentials. -/
theorem ad_proj_lg {u : Mat D K} (hu : Unip c u) : ad c (Ad.proj c (lg u)) = lg u := by
  have hx : IsNilpotent (lg u) := ⟨_, lg_pow hu.2⟩
  have e1 : IsNilpotent.exp (lg u) = u := by rw [← ex_eq (lg_pow hu.2), ex_lg hu.2]
  have hcm := LieArith.isNilpotent_commOp (F := K) hx
  have hn : IsNilpotent (toLinAlgEquiv' u - 1) := by
    rw [← map_one toLinAlgEquiv', ← map_sub]; exact IsNilpotent.map ⟨_, hu.2⟩ _
  refine (Ad.eq_ad_proj hc fun y z => ?_).symm
  have := log_intertwine hn (IsNilpotent.isNilpotent_exp_sub_one hcm) (adL c) (fun v => by
    rw [LieArith.exp_commOp hx, e1]
    change ad c (u *ᵥ v) = u * ad c v * _
    rw [mul_ad_of_preserves hu.1, mul_assoc, show u * IsNilpotent.exp (-lg u) = 1 by
      rw [← hx.exp_mul_exp_neg_self, e1], mul_one]) y
  rw [IsNilpotent.log_exp hcm, LieArith.commOp_apply, ← IsNilpotent.map_log ⟨_, hu.2⟩,
    ← lg_eq hu.2] at this
  have := congrArg (· *ᵥ z) this
  simp only [LieArith.adL_apply, sub_mulVec, ← mulVec_mulVec, ad_mulVec, toLinAlgEquiv'_apply]
    at this
  rw [this, sub_add_cancel]

/-! ### The Weyl element -/

/-- Coordinates in the span of a triple. -/
def tri (x h f : Vec D K) (a b d : K) : Vec D K := a • x + b • h + d • f

section Triple
variable {x h f : Vec D K} (hx : ad c x ^ D = 0) (hf : ad c f ^ D = 0) (hxf : br c x f = h)
  (hhx : br c h x = (2 : K) • x) (hhf : br c h f = -((2 : K) • f))

theorem tri_add (a b d a' b' d' : K) :
    tri x h f a b d + tri x h f a' b' d' = tri x h f (a + a') (b + b') (d + d') := by
  simp only [tri]; module

theorem tri_smul (t a b d : K) : t • tri x h f a b d = tri x h f (t * a) (t * b) (t * d) := by
  simp only [tri]; module

theorem tri_zero : tri x h f 0 0 0 = 0 := by simp [tri]

include hc hxf in
theorem ad_x_tri (hhx : br c h x = (2 : K) • x) (a b d : K) :
    br c x (tri x h f a b d) = tri x h f (-2 * b) d 0 := by
  simp only [tri, br_add_right, br_smul_right, hc.alt, hxf, br_swap hc x h, hhx]
  module

include hc hxf in
theorem ad_f_tri (hhf : br c h f = -((2 : K) • f)) (a b d : K) :
    br c f (tri x h f a b d) = tri x h f 0 (-a) (2 * b) := by
  simp only [tri, br_add_right, br_smul_right, hc.alt, br_swap hc f x, hxf, br_swap hc f h, hhf]
  module

include hc hx hxf hhx in
theorem E_x_tri (t a b d : K) :
    E c (t • x) *ᵥ tri x h f a b d = tri x h f (a - 2 * t * b - t ^ 2 * d) (b + t * d) d := by
  have key : ∀ a b d, ad c (t • x) *ᵥ tri x h f a b d = tri x h f (t * (-2 * b)) (t * d) (t * 0) :=
    fun a b d => by rw [ad_smul, smul_mulVec, ad_mulVec, ad_x_tri hc hxf hhx, tri_smul]
  rw [E, ex_mulVec_three (by rw [ad_smul]; exact smul_pow_D hx t)]
  · simp only [key, tri_smul, tri_add]
    congr 1 <;> ring
  · simp only [key]; rw [← tri_zero (x := x) (h := h) (f := f)]; congr 1 <;> ring

include hc hf hxf hhf in
theorem E_f_tri (s a b d : K) :
    E c (s • f) *ᵥ tri x h f a b d = tri x h f a (b - s * a) (d + 2 * s * b - s ^ 2 * a) := by
  have key : ∀ a b d, ad c (s • f) *ᵥ tri x h f a b d = tri x h f (s * 0) (s * -a) (s * (2 * b)) :=
    fun a b d => by rw [ad_smul, smul_mulVec, ad_mulVec, ad_f_tri hc hxf hhf, tri_smul]
  rw [E, ex_mulVec_three (by rw [ad_smul]; exact smul_pow_D hf s)]
  · simp only [key, tri_smul, tri_add]
    congr 1 <;> ring
  · simp only [key]; rw [← tri_zero (x := x) (h := h) (f := f)]; congr 1 <;> ring

/-- The Weyl element at scale `t`. -/
def weyl (c : Bracket D K) (x f : Vec D K) (t : K) : Mat D K :=
  E c (t • x) * E c ((-t⁻¹) • f) * E c (t • x)

theorem tri_x' (a : K) : tri x h f a 0 0 = a • x := by simp [tri]
theorem tri_f (d : K) : tri x h f 0 0 d = d • f := by simp [tri]

include hc hx hf hxf hhx hhf in
theorem weyl_x {t : K} (ht : t ≠ 0) : weyl c x f t *ᵥ x = (-(t ^ 2)⁻¹) • f := by
  conv_lhs => arg 2; rw [← one_smul K x, ← tri_x' (h := h) (f := f)]
  rw [weyl, ← mulVec_mulVec, ← mulVec_mulVec, E_x_tri hc hx hxf hhx, E_f_tri hc hf hxf hhf,
    E_x_tri hc hx hxf hhx, ← tri_f (x := x) (h := h)]
  congr 1 <;> field_simp <;> ring

include hc hx hf hxf hhx hhf in
theorem weyl_f {t : K} (ht : t ≠ 0) : weyl c x f t *ᵥ f = (-(t ^ 2)) • x := by
  conv_lhs => arg 2; rw [← one_smul K f, ← tri_f (x := x) (h := h)]
  rw [weyl, ← mulVec_mulVec, ← mulVec_mulVec, E_x_tri hc hx hxf hhx, E_f_tri hc hf hxf hhf,
    E_x_tri hc hx hxf hhx, ← tri_x' (h := h) (f := f)]
  congr 1 <;> field_simp <;> ring

end Triple

theorem E_add {x : Vec D K} (hx : ad c x ^ D = 0) (s t : K) :
    E c ((s + t) • x) = E c (s • x) * E c (t • x) := by
  simp only [E, add_smul, ad_add, ad_smul]
  exact ex_add (((Commute.refl _).smul_left _).smul_right _) (smul_pow_D hx _) (smul_pow_D hx _)

include hc in
theorem rootAt_of_charZero {u : Mat D K} (hu : Unip c u) (hu1 : u ≠ 1) : RootAt c u := by
  set x := Ad.proj c (lg u) with hxdef
  have hl : lg u = ad c x := (ad_proj_lg hc hu).symm
  have hx : ad c x ^ D = 0 := hl ▸ lg_pow hu.2
  have hline : ∀ s, line u s = E c (s • x) := fun s => by rw [line, E, ad_smul, hl]
  have h1 : line u 1 = u := by rw [line, one_smul, ex_lg hu.2]
  refine ⟨h1, fun s => hline s ▸ unip_E hc hx s, fun s s' => by simp only [hline, E_add hx],
    fun t ht => ?_⟩
  have hx0 : x ≠ 0 := fun h0 => hu1 (by
    rw [← h1, hline, h0, smul_zero, E, LieArith.ad_zero, ex_eq (pow_D IsNilpotent.zero),
      IsNilpotent.exp_zero])
  let B : SBr D K := ⟨c, hc⟩
  have hn : IsNilpotent (LieAlgebra.ad K (LieOf B) ((LieOf.vec B).symm x)) := by
    rw [LieOf.ad_eq]; exact IsNilpotent.map ⟨_, hx⟩ _
  obtain ⟨h, f, T⟩ := TauCeti.exists_isSl2Triple_of_isNilpotent_ad (K := K) hn hx0
  have hxf : br c x (LieOf.vec B f) = LieOf.vec B h := T.lie_e_f
  have hhx : br c (LieOf.vec B h) x = (2 : K) • x := T.lie_h_e_smul K
  have hhf : br c (LieOf.vec B h) (LieOf.vec B f) = -((2 : K) • LieOf.vec B f) :=
    T.lie_lie_smul_f K
  have hf : ad c (LieOf.vec B f) ^ D = 0 := by
    have := T.isNilpotent_toEnd_f (K := K) (M := LieOf B)
    change IsNilpotent (LieAlgebra.ad K (LieOf B) f) at this
    rw [LieOf.ad_eq] at this
    exact pow_D (LieOf.isNilpotent_toLin_iff.1 this)
  generalize LieOf.vec B f = f' at hxf hhf hf
  generalize LieOf.vec B h = h' at hxf hhx hhf
  let g : Fin 5 → Mat D K := ![E c (t • x), E c ((-t⁻¹) • f'), E c ((t + 1) • x),
    E c ((-(1 : K)⁻¹) • f'), E c ((1 : K) • x)]
  have hg : ∀ i, Unip c (g i) := fun i => by
    fin_cases i
    exacts [unip_E hc hx _, unip_E hc hf _, unip_E hc hx _, unip_E hc hf _, unip_E hc hx _]
  have hp : prod5 g = weyl c x f' t * weyl c x f' 1 := by
    simp [prod5, g, weyl, E_add hx, mul_assoc]
  refine ⟨g, hg, fun s => ?_⟩
  have hpr : PreservesBracket c (prod5 g) :=
    preserves_mul (preserves_mul (preserves_mul (preserves_mul (hg 0).1 (hg 1).1) (hg 2).1)
      (hg 3).1) (hg 4).1
  have hs : prod5 g *ᵥ x = t ^ 2 • x := by
    rw [hp, ← mulVec_mulVec, weyl_x hc hx hf hxf hhx hhf one_ne_zero, mulVec_smul,
      weyl_f hc hx hf hxf hhx hhf ht, smul_smul]
    simp
  rw [hline, hline]
  refine ex_intertwine ?_
  rw [mul_ad_of_preserves hpr, mulVec_smul, hs, smul_smul, mul_comm s]

end Char0

/-! ### Transfer -/

namespace UP
variable {W : UP} {D : ℕ}

theorem m_ex (a : ∀ n, Mat D (W.F n)) : W.m D (fun n => ex (a n)) = ex (W.m D a) := by
  simp only [ex, m_sum, m_smul, m_pow, π_inv, π_natCast]

theorem m_lg (a : ∀ n, Mat D (W.F n)) : W.m D (fun n => lg (a n)) = lg (W.m D a) := by
  simp only [lg, div_eq_mul_inv, m_sum, m_smul, m_pow, m_sub, m_one']
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have : ((-1 : W.K) ^ (i + 1)) = W.π fun n => (-1 : W.F n) ^ (i + 1) := by
    rw [show ((-1 : W.K) ^ (i + 1)) = (((-1 : ℤ) ^ (i + 1) : ℤ) : W.K) by simp,
      ← map_intCast W.π]
    congr 1; funext n; simp
  rw [this, ← π_natCast, ← π_inv, ← map_mul]; rfl

theorem m_line (a : ∀ n, Mat D (W.F n)) (s : ∀ n, W.F n) :
    W.m D (fun n => line (a n) (s n)) = line (W.m D a) (W.π s) := by
  simp only [line, m_ex, m_smul, m_lg]

theorem unip_iff (c : ∀ n, Bracket D (W.F n)) (a : ∀ n, Mat D (W.F n)) :
    Unip (W.b c) (W.m D a) ↔ W.Ev fun n => Unip (c n) (a n) := by
  simp only [Unip, b_pres, ← m_one' (W := W), ← m_sub, ← m_pow, m_zero, Ev, eventually_and]

end UP

open UP in
/-- **Root groups in large characteristic.** -/
theorem large_rootAt (D : ℕ) : Large fun F _ _ => ∀ c : Bracket D F, IsSemisimple c →
    ∀ u, Unip c u → u ≠ 1 → RootAt c u :=
  large_of_up fun W => ev_all fun c => ev_imp.1 fun hc => ev_all fun u => ev_imp.1 fun hu =>
    ev_imp.1 fun hu1 => by
  obtain ⟨h1, h2, h3, h4⟩ := rootAt_of_charZero ((b_semi c).2 hc) ((unip_iff c u).2 hu)
    fun e => by obtain ⟨n, a, b⟩ := (hu1.and (m_one.1 e)).exists; exact a b
  have e1 : W.Ev fun n => line (u n) 1 = u n := by
    refine m_eq.1 ?_; rw [m_line, show W.π (fun _ => 1) = 1 from map_one _]; exact h1
  have e2 : W.Ev fun n => ∀ s, Unip (c n) (line (u n) s) :=
    ev_all fun s => (unip_iff c _).1 (m_line u s ▸ h2 _)
  have e3 : W.Ev fun n => ∀ s s', line (u n) (s + s') = line (u n) s * line (u n) s' :=
    ev_all fun s => ev_all fun s' => by
      refine m_eq.1 ?_; rw [m_mul, m_line, m_line, m_line, show W.π (fun n => s n + s' n) = _ from
        map_add W.π s s']
      exact h3 _ _
  have e4 : W.Ev fun n => ∀ t : W.F n, t ≠ 0 → ∃ g : Fin 5 → Mat D (W.F n),
      (∀ i, Unip (c n) (g i)) ∧ ∀ s, prod5 g * line (u n) s = line (u n) (t ^ 2 * s) * prod5 g :=
    ev_all fun t => ev_imp.1 fun ht => by
      obtain ⟨g, hg, hgs⟩ := h4 _ (ne_zero_iff.2 ht)
      choose G hG using fun i => m_surj (g i)
      have hp : W.m D (fun n => prod5 fun i => G i n) = prod5 g := by simp [prod5, hG]
      have a1 : W.Ev fun n => ∀ i, Unip (c n) (G i n) :=
        eventually_all.2 fun i => (unip_iff c _).1 (hG i ▸ hg i)
      have a2 : W.Ev fun n => ∀ s, (prod5 fun i => G i n) * line (u n) s =
          line (u n) (t n ^ 2 * s) * prod5 fun i => G i n := ev_all fun s => by
        refine m_eq.1 ?_; rw [m_mul, m_mul, hp, m_line, m_line, π_mul, π_pow]; exact hgs _
      exact (a1.and a2).mono fun n h => ⟨_, h⟩
  filter_upwards [e1, e2, e3, e4] with n a b d e using ⟨a, b, d, e⟩

end

end LevelTheory.Loc
