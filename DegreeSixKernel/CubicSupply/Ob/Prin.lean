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
public import DegreeSixKernel.CubicSupply.Ob.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Local principality of right ideals stable under the involution -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
variable {Z : Setup} {v : Place}

open WithZero in
/-- A bounded family of values containing a nonzero one has a largest member. -/
theorem exists_max_val {X : Type} (P : X → Prop) (f : X → Kv v) (k : ℕ)
    (hb : ∀ x, P x → VDeep v (-k) (f x)) {x₀ : X} (h₀ : P x₀) (hf : f x₀ ≠ 0) :
    ∃ x, P x ∧ f x ≠ 0 ∧ ∀ y, P y → Valued.v (f y) ≤ Valued.v (f x) := by
  classical
  let Q : ℕ → Prop := fun j ↦ ∃ x, P x ∧ ¬ VDeep v ((j : ℤ) - k + 1) (f x)
  have hQ : ∃ j, Q j := by
    obtain ⟨j, hj⟩ := exists_valued_eq hf
    refine ⟨(j + k).toNat, x₀, h₀, fun h ↦ ?_⟩
    rw [VDeep, hj, exp_le_exp] at h; omega
  obtain ⟨x, hx, hxd⟩ := Nat.find_spec hQ
  have hle : VDeep v ((Nat.find hQ : ℤ) - k) (f x) := by
    rcases Nat.eq_zero_or_pos (Nat.find hQ) with h | h
    · rw [h]; simpa using hb x hx
    · by_contra hn
      refine Nat.find_min hQ (m := Nat.find hQ - 1) (by omega) ⟨x, hx, ?_⟩
      rwa [show ((Nat.find hQ - 1 : ℕ) : ℤ) - k + 1 = (Nat.find hQ : ℤ) - k by omega]
  have hge : exp (-((Nat.find hQ : ℤ) - k)) ≤ Valued.v (f x) :=
    not_not.1 (mt vdeep_succ_of_not_le hxd)
  refine ⟨x, hx, fun h ↦ hxd (h ▸ vdeep_null _), fun y hy ↦ le_trans ?_ hge⟩
  rcases Nat.eq_zero_or_pos (Nat.find hQ) with h | h
  · rw [h]; simpa [VDeep] using hb y hy
  · have := Nat.find_min hQ (m := Nat.find hQ - 1) (by omega)
    by_contra hn
    exact this ⟨y, hy, by
      rwa [show ((Nat.find hQ - 1 : ℕ) : ℤ) - k + 1 = (Nat.find hQ : ℤ) - k by omega]⟩

/-! ## The trace from values of the norm -/

/-- `det (1 + t y)`. -/
def nv1 (y : Z.D) (t : ℚ) : ℚ := nrdQ (1 + t • y)

theorem nv1_eq (y : Z.D) {t : ℚ} (ht : t ≠ 0) : nv1 y t =
    (chr y).coeff 0 * t ^ 6 - (chr y).coeff 1 * t ^ 5 + (chr y).coeff 2 * t ^ 4 -
      (chr y).coeff 3 * t ^ 3 + (chr y).coeff 4 * t ^ 2 + trd y * t + 1 := by
  have e : (1 : Z.D) + t • y = (-t) • (algebraMap ℚ Z.D (-t⁻¹) - y) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul,
      show -t * -t⁻¹ = 1 by field_simp, one_smul, neg_smul, sub_neg_eq_add]
  have h6 := coeff_chr_n y
  rw [Z.six] at h6
  have h5 : trd y = -(chr y).coeff 5 := by
    change -(chr y).coeff (Z.n - 1) = _; rw [Z.six]
  rw [nv1, e, nrdQ_smul, ← eval_chr, eval_eq_sum_range, chr_natDegree, Z.six, h5]
  simp only [sum_range_succ, sum_range_zero, h6]
  field_simp
  ring

theorem trd_interp (y : Z.D) : ((60 : ℕ) : ℚ) * trd y =
    ((-147 : ℤ) : ℚ) + ((360 : ℤ) : ℚ) * nv1 y ((1 : ℕ) : ℚ) +
      ((-450 : ℤ) : ℚ) * nv1 y ((2 : ℕ) : ℚ) + ((400 : ℤ) : ℚ) * nv1 y ((3 : ℕ) : ℚ) +
      ((-225 : ℤ) : ℚ) * nv1 y ((4 : ℕ) : ℚ) + ((72 : ℤ) : ℚ) * nv1 y ((5 : ℕ) : ℚ) +
      ((-10 : ℤ) : ℚ) * nv1 y ((6 : ℕ) : ℚ) := by
  rw [nv1_eq, nv1_eq, nv1_eq, nv1_eq, nv1_eq, nv1_eq] <;> try norm_num
  ring

theorem gq_trd_of_nv1 (h60 : ¬ v.prime ∣ 60) {y : Z.D}
    (h : ∀ t : ℕ, GQ v 0 (nv1 y t)) : GQ v 0 (trd y) := by
  refine gq_of_mul_nat h60 ?_
  rw [trd_interp]
  have k : ∀ (c : ℤ) (t : ℕ), GQ v 0 ((c : ℚ) * nv1 y t) := fun c t => gq_mul0 (gq_int c) (h t)
  exact gq_add (gq_add (gq_add (gq_add (gq_add (gq_add (gq_int _) (k _ _)) (k _ _)) (k _ _))
    (k _ _)) (k _ _)) (k _ _)

/-! ## Even and odd parts -/

variable (I : Invol Z)

/-- Twice the part commuting with `s`. -/
def evn (x : Z.D) : Z.D := x + I.s * x * I.s⁻¹

/-- Twice the part anticommuting with `s`. -/
def odd (x : Z.D) : Z.D := x - I.s * x * I.s⁻¹

/-- `x` anticommutes with `s`. -/
def Anti (x : Z.D) : Prop := x * I.s = -(I.s * x)

variable {I}

theorem evn_add_odd (x : Z.D) : evn I x + odd I x = ((2 : ℕ) : ℚ) • x := by
  unfold evn odd; rw [Nat.cast_ofNat, two_smul]; abel

theorem conj_s_s (x : Z.D) : I.s * (I.s * x * I.s⁻¹) * I.s⁻¹ = x := by
  rw [← mul_assoc, s_mul_assoc', s_inv, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, inv_smul_smul₀ r_ne', smul_mul_assoc, mul_assoc, s_sq, mul_smul_comm, mul_one,
    inv_smul_smul₀ r_ne']

theorem comm_of_conj {x : Z.D} (h : I.s * x * I.s⁻¹ = x) : Commute x I.s :=
  ((mul_inv_eq_iff_eq_mul₀ (s_ne I)).1 h).symm

theorem anti_of_conj {x : Z.D} (h : I.s * x * I.s⁻¹ = -x) : Anti I x := by
  rw [Anti, (mul_inv_eq_iff_eq_mul₀ (s_ne I)).1 h, neg_mul, neg_neg]

theorem comm_evn (x : Z.D) : Commute (evn I x) I.s :=
  comm_of_conj (by unfold evn; rw [mul_add, add_mul, conj_s_s, add_comm])

theorem anti_odd (x : Z.D) : Anti I (odd I x) :=
  anti_of_conj (by unfold odd; rw [mul_sub, sub_mul, conj_s_s, neg_sub])

theorem Anti.comm {x y : Z.D} (hx : Anti I x) (hy : Anti I y) : Commute (x * y) I.s := by
  show x * y * I.s = I.s * (x * y)
  rw [mul_assoc, hy, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, mul_assoc]

theorem trd_anti {x : Z.D} (hx : Anti I x) : trd x = 0 := by
  have : I.s * x * I.s⁻¹ = -x := by
    rw [mul_inv_eq_iff_eq_mul₀ (s_ne I), neg_mul, hx, neg_neg]
  have h := trd_comm (I.s * x) I.s⁻¹
  rw [this, inv_mul_cancel_left₀ (s_ne I), map_neg] at h
  linarith

theorem trd_evn {z : Z.D} (hz : Commute z I.s) (u : Z.D) :
    trd (z * evn I u) = ((2 : ℕ) : ℚ) * trd (z * u) := by
  have : trd (z * odd I u) = 0 := trd_anti (I := I) (by
    rw [Anti, mul_assoc, anti_odd u, mul_neg, ← mul_assoc, hz.eq, mul_assoc])
  have h := congrArg (fun x => trd (z * x)) (evn_add_odd (I := I) u)
  simp only [mul_add, map_add, this, add_zero, mul_smul_comm, map_smul, smul_eq_mul] at h
  exact h

theorem exists_anti (I : Invol Z) : ∃ κ : Z.D, κ ≠ 0 ∧ Anti I κ := by
  by_contra hne
  have hc : I.s ∈ Subalgebra.center ℚ Z.D := Subalgebra.mem_center_iff.2 fun b => by
    by_contra hb
    refine hne ⟨I.s * b - b * I.s, sub_ne_zero.2 (Ne.symm hb), ?_⟩
    rw [Anti, sub_mul, mul_sub, mul_assoc b, s_sq, s_mul_assoc', mul_smul_comm, mul_one,
      mul_assoc, neg_sub]
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff ℚ).1 hc
  have : algebraMap ℚ Z.D (a * a) = algebraMap ℚ Z.D I.r := by
    rw [map_mul, ← ha, I.sq, map_intCast]
  have h := (algebraMap ℚ Z.D).injective this
  have : (I.r : ℚ) < 0 := Int.cast_lt_zero.2 I.neg
  nlinarith [mul_self_nonneg a]

/-! ## Good places -/

/-- The places at which the principality argument applies. -/
structure GoodPl (I : Invol Z) (v : Place) : Prop where
  n60 : ¬ v.prime ∣ 60
  s : Uv v I.s
  dual : ∀ i, GD v 0 (dual Z i)
  anti : ∃ κ, Uv v κ ∧ Anti I κ

theorem GoodPl.two (G : GoodPl I v) : ¬ v.prime ∣ 2 := fun h => G.n60 (h.trans (by norm_num))

theorem finite_not_goodPl (I : Invol Z) : {v : Place | ¬ GoodPl I v}.Finite := by
  obtain ⟨κ, hκ, ha⟩ := exists_anti I
  refine ((((finite_dvd (n := 60) (by norm_num)).union (finite_not_uv (s_ne I))).union
    (Set.finite_iUnion fun i => finite_not_gd (dual Z i))).union (finite_not_uv hκ)).subset ?_
  intro v hv
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not,
    not_exists] at h
  exact hv ⟨h.1.1.1, h.1.1.2, h.1.2, κ, h.2, ha⟩

theorem GoodPl.evn (G : GoodPl I v) {x : Z.D} (hx : GD v 0 x) : GD v 0 (evn I x) :=
  hx.add (gd_mul0 (gd_mul0 G.s.2.1 hx) G.s.2.2)

/-- An element of `Cn` whose multiples have integral norm is integral. -/
theorem GoodPl.gd_of_nv1 (G : GoodPl I v) {z : Z.D} (hz : Commute z I.s)
    (h : ∀ u, Commute u I.s → GD v 0 u → ∀ t : ℕ, GQ v 0 (nv1 (z * u) t)) : GD v 0 z := by
  refine gd_iff.2 fun i => ?_
  rw [← trd_dual, trd_comm]
  exact gq_of_mul_nat G.two (trd_evn hz _ ▸ gq_trd_of_nv1 G.n60 (h _ (comm_evn _) (G.evn (G.dual i))))

/-! ## Right ideals -/

/-- A bounded nonzero right `O_v`-ideal in `D`, stable under left multiplication by `s`. -/
structure RId (I : Invol Z) (v : Place) (J : AddSubgroup Z.D) : Prop where
  right : ∀ x ∈ J, ∀ o, GD v 0 o → x * o ∈ J
  left : ∀ x ∈ J, I.s * x ∈ J
  bd : ∃ k : ℕ, ∀ x ∈ J, GD v (-k) x
  ne : ∃ x ∈ J, x ≠ 0

/-- `x ∈ Cnˣ` generates `J`. -/
def Gen (I : Invol Z) (v : Place) (J : AddSubgroup Z.D) (x : Z.D) : Prop :=
  UnC I x ∧ ∀ y, y ∈ J ↔ GD v 0 (x⁻¹ * y)

theorem Gen.mem {J : AddSubgroup Z.D} {x : Z.D} (h : Gen I v J x) : x ∈ J :=
  (h.2 x).2 (by rw [inv_mul_cancel₀ h.1.2]; exact gd_one)

theorem Gen.left {J : AddSubgroup Z.D} {x a : Z.D} (h : Gen I v J x)
    (ha : ∀ y ∈ J, a * y ∈ J) : GD v 0 (x⁻¹ * a * x) := by
  rw [mul_assoc]; exact (h.2 _).1 (ha x h.mem)

namespace RId
variable {J : AddSubgroup Z.D} (H : RId I v J)
include H

theorem nat_smul {x : Z.D} (hx : x ∈ J) (t : ℕ) : (t : ℚ) • x ∈ J := by
  rw [Nat.cast_smul_eq_nsmul]; exact J.nsmul_mem hx t

theorem conj_mem (G : GoodPl I v) {x : Z.D} (hx : x ∈ J) : I.s * x * I.s⁻¹ ∈ J :=
  H.right _ (H.left x hx) _ G.s.2.2

theorem exists_even (G : GoodPl I v) : ∃ x, x ∈ J ∧ UnC I x := by
  obtain ⟨κ, hκ, ha⟩ := G.anti
  obtain ⟨x, hx, h0⟩ := H.ne
  have hc := H.conj_mem G hx
  by_cases he : evn I x = 0
  · have ho : odd I x ≠ 0 := fun ho => h0 (by
      have := evn_add_odd (I := I) x
      rw [he, ho, add_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num))
    exact ⟨_, H.right _ (J.sub_mem hx hc) _ hκ.2.1, (anti_odd x).comm ha, mul_ne_zero ho hκ.1⟩
  · exact ⟨_, J.add_mem hx hc, comm_evn x, he⟩

/-- **Local principality.** -/
theorem exists_gen (G : GoodPl I v) : ∃ x, Gen I v J x := by
  obtain ⟨k, hk⟩ := H.bd
  obtain ⟨x₀, h₀⟩ := H.exists_even G
  obtain ⟨x, ⟨hx, hu⟩, hf, hmax⟩ := exists_max_val (v := v) (fun x => x ∈ J ∧ UnC I x)
    (fun x => ((nrdQ x : ℚ) : Kv v)) (6 * k) (fun x hx => gd_nrd_bd (hk x hx.1)) h₀
    (Rat.cast_ne_zero.2 (nrd_ne h₀.2.2))
  have key : ∀ z, Commute z I.s → x * z ∈ J → GD v 0 z := fun z hz hm =>
    G.gd_of_nv1 hz fun u hu' huo t => by
      let y := 1 + (t : ℚ) • (z * u)
      have hy : x * y ∈ J := by
        simp only [y, mul_add, mul_one, mul_smul_comm, ← mul_assoc]
        exact J.add_mem hx (H.nat_smul (H.right _ hm _ huo) t)
      have hyc : Commute y I.s :=
        (Commute.one_left _).add_left ((hz.mul_left hu').smul_left _)
      change GQ v 0 (nrdQ y)
      rcases eq_or_ne y 0 with h0 | h0
      · rw [h0, nrdQ_zero]; exact gq_zero 0
      have := vdeep_div hf (hmax _ ⟨hy, hu.1.mul_left hyc, mul_ne_zero hu.2 h0⟩)
      rwa [map_mul, Rat.cast_mul, mul_div_cancel_left₀ _ hf] at this
  refine ⟨x, hu, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨κ, hκ, ha⟩ := G.anti
    have hc := H.conj_mem G hy
    have h1 : GD v 0 (x⁻¹ * evn I y) := key _ (hu.1.inv_left₀.mul_left (comm_evn y)) (by
      rw [mul_inv_cancel_left₀ hu.2]; exact J.add_mem hy hc)
    have h2 : GD v 0 (x⁻¹ * odd I y * κ) := by
      rw [mul_assoc]
      refine key _ (hu.1.inv_left₀.mul_left ((anti_odd y).comm ha)) ?_
      rw [mul_inv_cancel_left₀ hu.2]; exact H.right _ (J.sub_mem hy hc) _ hκ.2.1
    have h3 := gd_mul0 h2 hκ.2.2
    rw [mul_inv_cancel_right₀ hκ.1] at h3
    refine gd_of_smul_nat G.two ?_
    rw [← mul_smul_comm, ← evn_add_odd (I := I), mul_add]
    exact h1.add h3
  · have := H.right x hx _ hy
    rwa [mul_inv_cancel_left₀ hu.2] at this

end RId

/-- The preimage of `J` under left multiplication by `g`. -/
def pre (g : Z.D) (J : AddSubgroup Z.D) : AddSubgroup Z.D :=
  J.comap (AddMonoidHom.mulLeft g)

theorem mem_pre {g : Z.D} {J : AddSubgroup Z.D} {y : Z.D} : y ∈ pre g J ↔ g * y ∈ J := Iff.rfl

theorem RId.pre {J : AddSubgroup Z.D} (H : RId I v J) {g : Z.D} (hg : g ≠ 0)
    (hs : ∀ y ∈ J, g * I.s * g⁻¹ * y ∈ J) : RId I v (pre g J) where
  right y hy o ho := by rw [mem_pre, ← mul_assoc]; exact H.right _ hy o ho
  left y hy := by
    have := hs _ (mem_pre.1 hy)
    rwa [mul_assoc (g * I.s), inv_mul_cancel_left₀ hg, mul_assoc] at this
  bd := by
    obtain ⟨k, hk⟩ := H.bd
    obtain ⟨l, hl⟩ := exists_gd (v := v) g⁻¹
    refine ⟨l + k, fun y hy => ?_⟩
    have := GD.mul hl (hk _ (mem_pre.1 hy))
    rw [inv_mul_cancel_left₀ hg] at this
    exact gd_congr this (by push_cast; ring)
  ne := by
    obtain ⟨y, hy, h0⟩ := H.ne
    exact ⟨g⁻¹ * y, by rwa [mem_pre, mul_inv_cancel_left₀ hg],
      mul_ne_zero (inv_ne_zero hg) h0⟩

/-- A pair of generators of `J` and `g⁻¹ J`. -/
theorem RId.exists_pair {J : AddSubgroup Z.D} (H : RId I v J) (G : GoodPl I v) {g : Z.D}
    (hg : g ≠ 0) (hs : ∀ y ∈ J, g * I.s * g⁻¹ * y ∈ J) :
    ∃ x y, Gen I v J x ∧ Gen I v (Ob.pre g J) y ∧ Uv v (x⁻¹ * g * y) := by
  obtain ⟨x, hx⟩ := H.exists_gen G
  obtain ⟨y, hy⟩ := (H.pre hg hs).exists_gen G
  refine ⟨x, y, hx, hy, mul_ne_zero (mul_ne_zero (inv_ne_zero hx.1.2) hg) hy.1.2, ?_, ?_⟩
  · rw [mul_assoc]; exact (hx.2 _).1 hy.mem
  · have := (hy.2 (g⁻¹ * x)).1 (by rw [mem_pre, mul_inv_cancel_left₀ hg]; exact hx.mem)
    rwa [mul_inv_rev, mul_inv_rev, inv_inv]

/-! ## Generated ideals -/

/-- The right `O_v`-ideal generated by `A`. -/
def span (v : Place) (A : Set Z.D) : AddSubgroup Z.D :=
  AddSubgroup.closure {y | ∃ a ∈ A, ∃ o, GD v 0 o ∧ y = a * o}

theorem mem_span {A : Set Z.D} {a : Z.D} (ha : a ∈ A) : a ∈ span v A :=
  AddSubgroup.subset_closure ⟨a, ha, 1, gd_one, (mul_one a).symm⟩

theorem span_ind {A : Set Z.D} {P : Z.D → Prop} {y : Z.D} (hy : y ∈ span v A)
    (gen : ∀ a ∈ A, ∀ o, GD v 0 o → P (a * o)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (neg : ∀ x, P x → P (-x)) : P y := by
  induction hy using AddSubgroup.closure_induction with
  | mem y h => obtain ⟨a, ha, o, ho, rfl⟩ := h; exact gen a ha o ho
  | zero => exact zero
  | add x y _ _ h h' => exact add x y h h'
  | neg x _ h => exact neg x h

theorem span_right {A : Set Z.D} {y o : Z.D} (hy : y ∈ span v A) (ho : GD v 0 o) :
    y * o ∈ span v A :=
  span_ind (P := fun y => y * o ∈ span v A) hy
    (fun a ha o' ho' => AddSubgroup.subset_closure ⟨a, ha, _, gd_mul0 ho' ho, mul_assoc _ _ _⟩)
    (by rw [zero_mul]; exact zero_mem _)
    (fun x y h h' => by rw [add_mul]; exact add_mem h h')
    (fun x h => by rw [neg_mul]; exact neg_mem h)

theorem span_left {A : Set Z.D} {c : Z.D} (hc : ∀ a ∈ A, c * a ∈ span v A) {y : Z.D}
    (hy : y ∈ span v A) : c * y ∈ span v A :=
  span_ind (P := fun y => c * y ∈ span v A) hy
    (fun a ha o ho => by rw [← mul_assoc]; exact span_right (hc a ha) ho)
    (by rw [mul_zero]; exact zero_mem _)
    (fun x y h h' => by rw [mul_add]; exact add_mem h h')
    (fun x h => by rw [mul_neg]; exact neg_mem h)

theorem span_bd {A : Set Z.D} {k : ℕ} (hk : ∀ a ∈ A, GD v (-k) a) {y : Z.D}
    (hy : y ∈ span v A) : GD v (-k) y :=
  span_ind (P := GD v (-k)) hy
    (fun a ha o ho => gd_congr (GD.mul (hk a ha) ho) (add_zero _)) (gd_zero _)
    (fun _ _ h h' => h.add h') (fun _ h => h.neg)

theorem rid_span {A : Set Z.D} {k : ℕ} (hk : ∀ a ∈ A, GD v (-k) a) (h1 : (1 : Z.D) ∈ A)
    (hs : ∀ a ∈ A, I.s * a ∈ span v A) : RId I v (span v A) :=
  ⟨fun _ h _ ho => span_right h ho, fun _ h => span_left hs h, ⟨k, fun _ h => span_bd hk h⟩,
    1, mem_span h1, one_ne_zero⟩

end

end CubicSupply.Ob
end
