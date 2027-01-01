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

public import FunctionFieldKernel.Concrete.Base
public import FunctionFieldKernel.Local.Comm
public import FunctionFieldKernel.Local.Structure
public import FunctionFieldKernel.Group.Place

/-!
# The local input for Proposition 3.2

In `SL₂(k_v)` there is a fixed noncentral `α ∈ K` such that every congruence subgroup
contains a nonempty open set of regular semisimple elements `g` with split centralizer,
each of which commutes with some `b` having `b ^ N` close to `α`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Centrality

open KernelCore LocalGroup Filter Topology Matrix
open scoped Concrete

section Abs

variable {F : Type} [Field F] [LField F]

/-- The traceless part `g - g⁻¹`. -/
def dif (g : G F) : M2 F := mat g - mat g⁻¹

/-- The discriminant of `g`. -/
def dsc (g : G F) : F := trc g ^ 2 - 4

/-- `diag(s, -s)`. -/
def jd (s : F) : M2 F := diagonal ![s, -s]

/-- The Cayley transform `(1 + Y) / (1 - Y)` of a traceless matrix, written as
`(1 + Y)² / det (1 + Y)`. -/
def cay (Y : M2 F) : M2 F := ((1 + Y).det)⁻¹ • ((1 + Y) * (1 + Y))

theorem det_cay {Y : M2 F} (h : (1 + Y).det ≠ 0) : (cay Y).det = 1 := by
  rw [cay, det_smul, det_mul, Fintype.card_fin]; field_simp

theorem commute_cay (l : F) (g : G F) : Commute (cay (l • dif g)) (mat g) := by
  have h1 : Commute (mat g⁻¹) (mat g) := by
    rw [Commute, SemiconjBy, mat_inv_mul, mat_mul_inv]
  have h2 : Commute (1 + l • dif g) (mat g) :=
    (Commute.one_left _).add_left (((Commute.refl _).sub_left h1).smul_left l)
  exact (h2.mul_left h2).smul_left _

theorem mat_dg (u : Fˣ) : mat (dg u) = diagonal ![(u : F), (u : F)⁻¹] := by
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · exact dg_11 u

theorem dif_dg (u : Fˣ) : dif (dg u) = jd ((u : F) - (u : F)⁻¹) := by
  rw [dif, ← map_inv, mat_dg, mat_dg, jd, diagonal_sub]
  congr 1; ext i; fin_cases i <;> simp

theorem smul_jd (l s : F) : l • jd s = jd (l * s) := by
  rw [jd, jd, ← diagonal_smul]; congr 1; ext i; fin_cases i <;> simp

theorem one_add_jd (s : F) : 1 + jd s = diagonal ![1 + s, 1 - s] := by
  rw [jd, ← diagonal_one, diagonal_add]; congr 1; ext i; fin_cases i <;> simp [sub_eq_add_neg]

theorem det_jd (s : F) : (1 + jd s).det = (1 + s) * (1 - s) := by
  rw [one_add_jd, det_diagonal, Fin.prod_univ_two]; rfl

theorem aux_cay {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ * (a * a) = a / b := by field_simp

theorem aux_cay' {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ * (b * b) = (a / b)⁻¹ := by field_simp

theorem cay_jd (s : F) (w : Fˣ) (hw : (w : F) = (1 + s) / (1 - s)) (h1 : 1 + s ≠ 0)
    (h2 : 1 - s ≠ 0) : cay (jd s) = mat (dg w) := by
  rw [cay, det_jd, one_add_jd, diagonal_mul_diagonal, ← diagonal_smul, mat_dg]
  congr 1; ext i; fin_cases i
  · rw [hw]; exact aux_cay h1 h2
  · rw [hw]; exact aux_cay' h1 h2

theorem pu_sub_ne (h2 : vl (2 : F) = 1) (a : ℕ) :
    ((pu a : Fˣ) : F) - ((pu a : Fˣ) : F)⁻¹ ≠ 0 := by
  intro h
  apply ne_zero_of_not_sm (exact_pu h2 a).2
  rw [sq]
  nth_rw 2 [sub_eq_zero.1 h]
  rw [mul_inv_cancel₀ (Units.ne_zero _), sub_self]

end Abs

/-- For a nonconstant polynomial `f`, `(1 + f) / (1 - f)` has infinite order. -/
theorem poly_pow_ne {E : Type} [Field E] (h2 : (2 : E) ≠ 0) {f : Polynomial E}
    (hf : f.natDegree ≠ 0) {n : ℕ} (hn : n ≠ 0) : (1 + f) ^ n ≠ (1 - f) ^ n := by
  intro h
  have hc : IsCoprime (1 + f) (1 - f) := ⟨Polynomial.C (2 : E)⁻¹, Polynomial.C (2 : E)⁻¹, by
    have e : Polynomial.C (2 : E)⁻¹ * 2 = 1 := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
    linear_combination e⟩
  have hu : IsUnit (1 + f) := (hc.pow_right (n := n)).isUnit_of_dvd (h ▸ dvd_pow_self _ hn)
  have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
  rw [add_comm, ← Polynomial.C_1, Polynomial.natDegree_add_C] at hd
  exact hf hd

variable {k : Type} [Field k] [FFld k] (v : Place k)

/-- `SL₂(k_v)`. -/
abbrev SLv : Type := G (Kv v)

theorem continuous_mat : Continuous (mat (F := Kv v)) := continuous_subtype_val

theorem sm_iff_norm {n : ℤ} {x : Kv v} : Sm n x ↔ ‖x‖ ≤ ‖π (Kv v) ^ n‖ := by
  rw [Valued.toNormedField.norm_le_iff, ← vl_adic, ← vl_adic, vl_π_zpow]; rfl

theorem isOpen_sm (n : ℤ) : IsOpen {x : Kv v | Sm n x} := by
  refine Metric.isOpen_iff.2 fun x hx => ⟨‖π (Kv v) ^ n‖,
    norm_pos_iff.2 (zpow_ne_zero _ π_ne_zero), fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact (sm_congr ((sm_iff_norm v).2 hy.le)).2 hx

theorem isOpen_msm (n : ℤ) : IsOpen {A : M2 (Kv v) | MSm n A} := by
  simp only [MSm, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_sm v n).preimage (continuous_id.matrix_elem i j)

/-- The subgroups `K(m)` form a basis of neighbourhoods of `1`. -/
theorem exists_cong_subset {U : Set (SLv v)} (hU : U ∈ 𝓝 (1 : G _)) :
    ∃ m : ℕ, (cong (Kv v) m : Set (SLv v)) ⊆ U := by
  have hi : IsInducing (mat (F := Kv v)) := ⟨rfl⟩
  rw [hi.nhds_eq_comap] at hU
  obtain ⟨W, hW, hWU⟩ := mem_comap.1 hU
  have hW' : (W : Set (Fin 2 → Fin 2 → Kv v)) ∈ 𝓝 (fun i j => mat (1 : SLv v) i j) := hW
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW'
  have hlt : ‖π (Kv v)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, ← vl_adic, vl_π]
    exact lt_one_of_le_exp_neg_one le_rfl
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨m, fun g hg => hWU (hεW ?_)⟩
  change dist (fun i j => mat g i j) (fun i j => mat (1 : SLv v) i j) < ε
  refine (dist_pi_lt_iff hε).2 fun i => (dist_pi_lt_iff hε).2 fun j => ?_
  rw [dist_eq_norm]
  have := (sm_iff_norm v).1 (mem_cong.1 hg i j)
  rw [zpow_natCast, norm_pow] at this
  exact this.trans_lt hm

/-- A global uniformizer, read in `k_v`. -/
def yy : Kv v := emb k v (algebraMap (OInt k) k (KernelCore.Group.unif v))

theorem sm_yy : Sm 1 (yy v) := (KernelCore.Group.valued_algebraMap v _ |>.trans
  (KernelCore.Group.intValuation_unif v)).le

theorem unit_add_yy : vl (1 + yy v) = 1 := unit_of_sm_sub_one (by simpa using sm_yy v)

theorem unit_sub_yy : vl (1 - yy v) = 1 :=
  unit_of_sm_sub_one (by simpa using (sm_yy v).neg)

/-- The ratio `(1 + ϖ) / (1 - ϖ)` has infinite order. -/
theorem ratio_facts [RatF k] : (1 + yy v) ≠ 0 ∧ (1 - yy v) ≠ 0 ∧
    ∀ n : ℕ, n ≠ 0 → ((1 + yy v) / (1 - yy v)) ^ n ≠ 1 := by
  have h1 := ne_zero_of_unit (unit_add_yy v)
  have h2 := ne_zero_of_unit (unit_sub_yy v)
  refine ⟨h1, h2, fun n hn h => ?_⟩
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ h2)] at h
  let φ : Polynomial (Fq k) →+* Kv v :=
    (emb k v).comp ((algebraMap (OInt k) k).comp (RatF.poly (k := k)).toRingHom)
  have hφ : Function.Injective φ :=
    (emb k v).injective.comp (OInt.coe_injective.comp (RatF.poly (k := k)).injective)
  have e : φ (toPoly (KernelCore.Group.unif v)) = yy v := by simp [φ, toPoly, yy]
  refine poly_pow_ne (Ring.two_ne_zero (FFld.odd (k := k))) (f := toPoly (KernelCore.Group.unif v))
    (fun h0 => ?_) hn (hφ (by simpa [e] using h))
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.1 h0
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact KernelCore.Group.unif_ne_zero v (show yy v = 0 by rw [← e, ← ha, map_zero, map_zero])
  have hu : IsUnit (KernelCore.Group.unif v) := by
    have := (Polynomial.isUnit_C.2 ha0.isUnit).map (RatF.poly (k := k))
    rwa [ha, toPoly, RingEquiv.apply_symm_apply] at this
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
    ((sm_one_emb_int (k := k) v).1 (sm_yy v)) hu)

theorem exists_cong_of_eventually {γ : SLv v} {P : SLv v → Prop} (h : ∀ᶠ g in 𝓝 γ, P g) :
    ∃ n : ℕ, ∀ g, γ⁻¹ * g ∈ cong (Kv v) n → P g := by
  have hc : Continuous fun x : SLv v => γ * x := continuous_const.mul continuous_id
  obtain ⟨n, hn⟩ := exists_cong_subset v (U := (fun x => γ * x) ⁻¹' {g | P g})
    (hc.continuousAt.preimage_mem_nhds (by rwa [mul_one]))
  exact ⟨n, fun g hg => by simpa using hn hg⟩

theorem continuous_dif : Continuous (dif (F := Kv v)) :=
  (continuous_mat v).sub ((continuous_mat v).comp continuous_inv)

theorem continuous_dsc : Continuous (dsc (F := Kv v)) :=
  ((((continuous_mat v).matrix_elem 0 0).add ((continuous_mat v).matrix_elem 1 1)).pow 2).sub
    continuous_const

/-- **Local input.** -/
theorem exists_local [RatF k] {N : ℕ} (hN : N ≠ 0) :
    ∃ α ∈ K (Kv v), α * α ≠ 1 ∧ ∀ m n : ℕ, ∃ γ ∈ cong (Kv v) m, ∃ l : ℕ,
      ∀ g, γ⁻¹ * g ∈ cong (Kv v) l → (∃ z ≠ 0, z ^ 2 = dsc g) ∧
        ∃ b : SLv v, Commute (mat b) (mat g) ∧ α⁻¹ * b ^ N ∈ cong (Kv v) n := by
  obtain ⟨h1, h2, h3⟩ := ratio_facts v
  set y : Kv v := yy v
  let r : (Kv v)ˣ := Units.mk0 ((1 + y) / (1 - y)) (div_ne_zero h1 h2)
  have hr : vl (r : Kv v) = 1 := by
    change vl ((1 + y) / (1 - y)) = 1
    rw [div_eq_mul_inv]; exact unit_mul (unit_add_yy v) (unit_inv (unit_sub_yy v))
  let β : SLv v := dg r
  have hβ : cay (jd y) = mat β := cay_jd y r rfl h1 h2
  have hαK : β ^ N ∈ K (Kv v) := by
    rw [← map_pow]; refine dg_mem_K ?_
    rw [Units.val_pow_eq_pow_val]
    exact unit_pow hr N
  refine ⟨β ^ N, hαK, fun h => h3 (N * 2) (by omega) ?_, fun m n => ?_⟩
  · have := congrArg (fun g : SLv v => g 0 0) h
    simp only [β, ← map_pow, ← pow_two, ← pow_mul, dg_00, one_00,
      Units.val_pow_eq_pow_val] at this
    exact this
  let u : (Kv v)ˣ := pu m
  set s : Kv v := (u : Kv v) - (u : Kv v)⁻¹ with hs
  have hs0 : s ≠ 0 := pu_sub_ne (unit_two (Concrete.rc_ne v)) m
  let l : Kv v := y / s
  have hl : l • dif (dg u) = jd y := by rw [dif_dg, smul_jd, div_mul_cancel₀ _ hs0]
  have hdsc : dsc (dg u) = s ^ 2 := by rw [dsc, trc_dg, disc_eq]
  have hdet : (1 + l • dif (dg u)).det ≠ 0 := by rw [hl, det_jd]; exact mul_ne_zero h1 h2
  have hY : Continuous fun g : SLv v => 1 + l • dif g :=
    continuous_const.add ((continuous_dif v).const_smul l)
  have hD : Continuous fun g : SLv v => (1 + l • dif g).det := hY.matrix_det
  have hC : ContinuousAt (fun g : SLv v => cay (l • dif g) ^ N - mat (β ^ N)) (dg u) :=
    (((hD.continuousAt.inv₀ hdet).smul (hY.mul hY).continuousAt).pow N).sub continuousAt_const
  have h4 : s ^ 2 ≠ 0 := pow_ne_zero _ hs0
  have e1 : ∀ᶠ g in 𝓝 (dg u), (1 + l • dif g).det ≠ 0 := hD.continuousAt.eventually_ne hdet
  have e2 : ∀ᶠ g in 𝓝 (dg u), MSm n (cay (l • dif g) ^ N - mat (β ^ N)) :=
    hC.eventually_mem ((isOpen_msm v n).mem_nhds (by
      change MSm n (cay (l • dif (dg u)) ^ N - mat (β ^ N))
      rw [hl, hβ, mat_pow, sub_self]; exact MSm.zero _))
  have e3 : ∀ᶠ g in 𝓝 (dg u), Sm (ord (s ^ 2) + 1) (dsc g - s ^ 2) := by
    have hc : Continuous fun g : SLv v => dsc g - s ^ 2 :=
      (continuous_dsc v).sub continuous_const
    refine ((isOpen_sm v _).preimage hc).mem_nhds ?_
    change Sm _ (dsc (dg u) - s ^ 2); rw [hdsc, sub_self]; exact Sm.zero _
  obtain ⟨j, hj⟩ := exists_cong_of_eventually v (e1.and (e2.and (e3.and
    ((continuous_dsc v).continuousAt.eventually_ne (hdsc ▸ pow_ne_zero 2 hs0)))))
  refine ⟨dg u, cong_anti (Nat.le_succ m) (pu_mem m), j, fun g hg => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hj g hg
  have hlt : vl (dsc g - s ^ 2) < vl (s ^ 2) :=
    lt_of_not_ge fun h' => not_sm_ord_succ h4 (Sm.of_vl_le g3 h')
  obtain ⟨z, hz⟩ := exists_sqrt_congr (Concrete.rc_ne v) h4 hlt ⟨s, rfl⟩
  let b : SLv v := ⟨cay (l • dif g), det_cay g1⟩
  have hb : (β ^ N)⁻¹ * b ^ N ∈ cong (Kv v) n := inv_mul_mem_cong_of (h := b ^ N) hαK g2
  exact ⟨⟨z, fun h0 => g4 (by rw [← hz, h0]; simp), hz⟩, b, commute_cay l g, hb⟩

end Centrality

end
