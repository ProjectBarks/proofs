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

public import FunctionFieldKernel.Local.Cong

/-!
# Commutators in congruence subgroups (Lemma 18)

Everything is stated modulo an arbitrarily deep congruence subgroup, which replaces the
passage to closures. We assume odd residue characteristic.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace LocalGroup

variable {F : Type} [Field F] [LField F]

/-- The commutator `x y x⁻¹ y⁻¹`. -/
def cm {Γ : Type*} [Group Γ] (x y : Γ) : Γ := x * y * x⁻¹ * y⁻¹

theorem cm_mem {Γ : Type*} [Group Γ] {H : Subgroup Γ} {x y : Γ} (hx : x ∈ H) (hy : y ∈ H) :
    cm x y ∈ H := mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)

theorem cm_dg_un (u : Fˣ) (x : F) : cm (dg u) (un x) = un (((u : F) ^ 2 - 1) * x) := by
  rw [cm, dg_mul_un_mul_inv, ← un_neg, ← un_add]; congr 1; ring

theorem cm_dg_lo (u : Fˣ) (x : F) : cm (dg u) (lo x) = lo (((u : F)⁻¹ ^ 2 - 1) * x) := by
  rw [cm, dg_mul_lo_mul_inv, ← lo_neg, ← lo_add]; congr 1; ring

theorem cm_un_lo (x y : F) : (cm (un x) (lo y)) 0 0 = 1 + x * y + x * y * (x * y) ∧
    (cm (un x) (lo y)) 0 1 = -(x * (x * y)) ∧ (cm (un x) (lo y)) 1 0 = y * (x * y) ∧
    (cm (un x) (lo y)) 1 1 = 1 - x * y := by
  simp only [cm, mul_apply, inv_00, inv_01, inv_10, inv_11, un_00, un_01, un_10, un_11, lo_00,
    lo_01, lo_10, lo_11]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-! ### First-order expansion of commutators -/

/-- The Lie bracket of `A - 1` and `B - 1`. -/
def br (g h : G F) : M2 F := (mat g - 1) * (mat h - 1) - (mat h - 1) * (mat g - 1)

theorem msm_br {a b : ℤ} {g h : G F} (hg : MSm a (mat g - 1)) (hh : MSm b (mat h - 1)) :
    MSm (a + b) (br g h) := (hg.mul hh).sub (hh.mul' hg (by omega))

theorem msm_cm {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g h : G F} (hg : MSm a (mat g - 1))
    (hh : MSm b (mat h - 1)) : MSm (a + b + min a b) (mat (cm g h) - 1 - br g h) := by
  have e : mat (cm g h) - 1 - br g h =
      br g h * ((mat g⁻¹ - 1) * (mat h⁻¹ - 1) + (mat g⁻¹ - 1) + (mat h⁻¹ - 1)) := by
    have e1 : br g h = mat g * mat h - mat h * mat g := by unfold br; noncomm_ring
    have e2 : (mat g⁻¹ - 1) * (mat h⁻¹ - 1) + (mat g⁻¹ - 1) + (mat h⁻¹ - 1) =
        mat g⁻¹ * mat h⁻¹ - 1 := by noncomm_ring
    have e3 : mat h * mat g * (mat g⁻¹ * mat h⁻¹) = 1 := by
      rw [← mul_assoc, mul_assoc (mat h), mat_mul_inv, mul_one, mat_mul_inv]
    have e4 : br g h * (mat g⁻¹ * mat h⁻¹) = mat (cm g h) - 1 := by
      rw [e1, sub_mul, e3]
      simp only [cm, mat_mul, mul_assoc]
    rw [e2, mul_sub, mul_one, e4]
  rw [e]
  have hg' := msm_inv_sub_one hg
  have hh' := msm_inv_sub_one hh
  exact (msm_br hg hh).mul (((hg'.mul' hh' (by omega)).add (hg'.mono (min_le_left _ _))).add
    (hh'.mono (min_le_right _ _)))

theorem msm_cm_sub_one {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g h : G F}
    (hg : MSm a (mat g - 1)) (hh : MSm b (mat h - 1)) : MSm (a + b) (mat (cm g h) - 1) := by
  simpa using ((msm_cm ha hb hg hh).mono (k := a + b) (by omega)).add (msm_br hg hh)

theorem cm_mem_cong {a b : ℕ} {g h : G F} (hg : g ∈ cong F a) (hh : h ∈ cong F b) :
    cm g h ∈ cong F (a + b) := by
  rw [mem_cong]; exact_mod_cast msm_cm_sub_one (by omega) (by omega) hg hh

theorem msm_sub_of_inv_mul {k : ℤ} {g h : G F} (hg : g ∈ K F) (hd : MSm k (mat (g⁻¹ * h) - 1)) :
    MSm k (mat h - mat g) := by
  have : mat h - mat g = mat g * (mat (g⁻¹ * h) - 1) := by
    rw [mul_sub, mul_one, ← mat_mul, mul_inv_cancel_left]
  rw [this]
  exact (msm_of_mem_cong hg).mul' hd (by omega)

theorem msm_symm {k : ℤ} {A B : M2 F} (h : MSm k (A - B)) : MSm k (B - A) := by
  simpa using h.neg

theorem msm_trans {k : ℤ} {A B C : M2 F} (h1 : MSm k (A - B)) (h2 : MSm k (B - C)) :
    MSm k (A - C) := by simpa using h1.add h2

theorem msm_congr {k l : ℤ} {A B : M2 F} (hkl : k ≤ l) (h : MSm l (A - B)) :
    MSm k (A - 1) ↔ MSm k (B - 1) :=
  ⟨fun H => by simpa using H.sub (h.mono hkl), fun H => by simpa using (h.mono hkl).add H⟩

/-- Perturbing both arguments by one more level perturbs the commutator by one more level. -/
theorem msm_cm_congr {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) {g g' h h' : G F}
    (hg : MSm a (mat g - 1)) (hh : MSm b (mat h - 1)) (hg' : MSm (a + 1) (mat g' - mat g))
    (hh' : MSm (b + 1) (mat h' - mat h)) : MSm (a + b + 1) (mat (cm g' h') - mat (cm g h)) := by
  have kg := (msm_congr (by omega) hg').2 hg
  have kh := (msm_congr (by omega) hh').2 hh
  have e1 := (msm_cm (by omega) (by omega) kg kh).mono (k := a + b + 1) (by omega)
  have e2 := (msm_cm (by omega) (by omega) hg hh).mono (k := a + b + 1) (by omega)
  have e3 : MSm (a + b + 1) (br g' h' - br g h) := by
    have : br g' h' - br g h = ((mat g' - mat g) * (mat h' - 1) + (mat g - 1) * (mat h' - mat h)) -
        ((mat h' - mat h) * (mat g' - 1) + (mat h - 1) * (mat g' - mat g)) := by
      unfold br; noncomm_ring
    rw [this]
    exact ((hg'.mul' kh (by omega)).add (hg.mul' hh' (by omega))).sub
      ((hh'.mul' kg (by omega)).add (hh.mul' hg' (by omega)))
  convert ((e1.add e3).sub e2) using 1
  abel

/-! ### Approximation by a subgroup -/

/-- `g` lies in `H` modulo `K(n)`. -/
def Apx (H : Subgroup (G F)) (n : ℕ) (g : G F) : Prop := ∃ h ∈ H, MSm n (mat h - mat g)

namespace Apx

variable {H : Subgroup (G F)} {n m : ℕ} {g g' : G F}

theorem of_mem (h : g ∈ H) : Apx H n g := ⟨g, h, by simpa using MSm.zero _⟩

theorem of_msm (h : Apx H n g') (e : MSm n (mat g' - mat g)) : Apx H n g :=
  let ⟨x, hx, hd⟩ := h; ⟨x, hx, msm_trans hd e⟩

theorem of_cong (h : g ∈ cong F n) : Apx H n g := ⟨1, one_mem _, msm_symm h⟩

theorem mono (h : Apx H n g) (hm : m ≤ n) : Apx H m g :=
  let ⟨x, hx, hd⟩ := h; ⟨x, hx, hd.mono (by exact_mod_cast hm)⟩

theorem mul (hg : g ∈ K F) (hg' : g' ∈ K F) (h : Apx H n g) (h' : Apx H n g') :
    Apx H n (g * g') := by
  obtain ⟨x, hx, hd⟩ := h
  obtain ⟨y, hy, he⟩ := h'
  refine ⟨x * y, mul_mem hx hy, ?_⟩
  have hx0 : MSm 0 (mat x) := by
    simpa using (hd.mono (Nat.cast_nonneg n)).add (msm_of_mem_cong hg)
  have : mat (x * y) - mat (g * g') = mat x * (mat y - mat g') + (mat x - mat g) * mat g' := by
    simp only [mat_mul]; noncomm_ring
  rw [this]
  exact (hx0.mul' he (by omega)).add (hd.mul' (msm_of_mem_cong hg') (by omega))

theorem cm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hg : g ∈ cong F a) (hh : g' ∈ cong F b)
    (h : Apx H (a + 1) g) (h' : Apx H (b + 1) g') : Apx H (a + b + 1) (LocalGroup.cm g g') := by
  obtain ⟨x, hx, hd⟩ := h
  obtain ⟨y, hy, he⟩ := h'
  refine ⟨_, cm_mem hx hy, ?_⟩
  exact_mod_cast msm_cm_congr (a := a) (b := b) (by exact_mod_cast ha) (by exact_mod_cast hb)
    hg hh (by exact_mod_cast hd) (by exact_mod_cast he)

end Apx

/-- Successive approximation, one level at a time. -/
theorem cong_le_of_apx {H : Subgroup (G F)} {c N : ℕ} (hN : cong F N ≤ H)
    (h : ∀ n, c ≤ n → ∀ g ∈ cong F n, Apx H (n + 1) g) : cong F c ≤ H := by
  have key : ∀ d n, N ≤ n + d → c ≤ n → cong F n ≤ H := by
    intro d
    induction d with
    | zero => exact fun n hn _ => (cong_anti (by omega)).trans hN
    | succ d ih =>
      intro n hn hc g hg
      obtain ⟨x, hx, hd⟩ := h n hc g hg
      have := ih (n + 1) (by omega) (by omega) (inv_mul_mem_cong_of (cong_le_K _ hg) hd)
      simpa using mul_mem hx (inv_mem this)
  exact key N c (by omega) le_rfl

/-! ### The graded pieces -/

/-- `H` contains `up(x)` modulo `K(n+1)` for all `x ∈ ϖ^n O`. -/
def Up (H : Subgroup (G F)) (n : ℕ) : Prop := ∀ x, Sm n x → Apx H (n + 1) (un x)

/-- `H` contains `lo(x)` modulo `K(n+1)` for all `x ∈ ϖ^n O`. -/
def Lo (H : Subgroup (G F)) (n : ℕ) : Prop := ∀ x, Sm n x → Apx H (n + 1) (lo x)

/-- `H` contains the diagonal part of `K(n)/K(n+1)`. -/
def Dg (H : Subgroup (G F)) (n : ℕ) : Prop := ∀ t, Sm n t → ∃ d ∈ cong F n, Apx H (n + 1) d ∧
  Sm ((n : ℤ) + 1) (d 0 0 - 1 - t) ∧ Sm ((n : ℤ) + 1) (d 0 1) ∧ Sm ((n : ℤ) + 1) (d 1 0)

theorem sm_trace' {k : ℤ} {g : G F} (hg : MSm k (mat g - 1)) :
    Sm (k + k) (g 0 0 - 1 + (g 1 1 - 1)) := by
  obtain ⟨h0, h1, h2, h3⟩ := msm_sub_one_iff.1 hg
  have : g 0 0 - 1 + (g 1 1 - 1) = g 0 1 * g 1 0 - (g 0 0 - 1) * (g 1 1 - 1) := by
    linear_combination det_eq g
  rw [this]
  exact (h1.mul h2).sub (h0.mul h3)

theorem msm_add_approx {a : ℤ} {g h : G F} (hg : MSm a (mat g - 1)) (hh : MSm a (mat h - 1)) :
    MSm (a + a) (mat (g * h) - 1 - ((mat g - 1) + (mat h - 1))) := msm_mul_approx hg hh

/-- The three standard directions span `K(n)/K(n+1)`. -/
theorem apx_of_up_lo_dg {H : Subgroup (G F)} {n : ℕ} (hn : 1 ≤ n) (hu : Up H n) (hl : Lo H n)
    (hd : Dg H n) {g : G F} (hg : g ∈ cong F n) : Apx H (n + 1) g := by
  obtain ⟨g0, g1, g2, g3⟩ := mem_cong'.1 hg
  obtain ⟨d, hdn, hda, d0, d1, d2⟩ := hd _ g0
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hU : un (g 0 1) ∈ cong F n := un_mem_cong.2 g1
  have hL : lo (g 1 0) ∈ cong F n := lo_mem_cong.2 g2
  have hUL := mul_mem hU hL
  refine ((hda.mul (cong_le_K _ hdn) (cong_le_K _ hUL)
    ((hu _ g1).mul (cong_le_K _ hU) (cong_le_K _ hL) (hl _ g2)))).of_msm ?_
  have e1 := (msm_add_approx (mem_cong.1 hU) (mem_cong.1 hL)).mono (k := n + 1) (by omega)
  have e2 := (msm_add_approx (mem_cong.1 hdn) (mem_cong.1 hUL)).mono (k := n + 1) (by omega)
  have e3 : MSm ((n : ℤ) + 1)
      ((mat d - 1) + ((mat (un (g 0 1)) - 1) + (mat (lo (g 1 0)) - 1)) - (mat g - 1)) := by
    refine forall2 ?_ ?_ ?_ ?_
    · simpa using d0
    · simpa using d1
    · simpa using d2
    · have := (((sm_trace' (mem_cong.1 hdn)).sub (sm_trace' (mem_cong.1 hg))).mono
        (k := n + 1) (by omega)).sub d0
      convert this using 1
      simp; ring
  have e4 : MSm ((n : ℤ) + 1) (mat (d * (un (g 0 1) * lo (g 1 0))) - mat g) := by
    convert (e2.add e1).add e3 using 1
    abel
  exact_mod_cast e4

theorem cong_le_of_up_lo_dg {H : Subgroup (G F)} {c N : ℕ} (hc : 1 ≤ c) (hN : cong F N ≤ H)
    (h : ∀ n, c ≤ n → Up H n ∧ Lo H n ∧ Dg H n) : cong F c ≤ H :=
  cong_le_of_apx hN fun n hn _ hg =>
    apx_of_up_lo_dg (hc.trans hn) (h n hn).1 (h n hn).2.1 (h n hn).2.2 hg

/-! ### Elements of exact valuation -/

theorem sm_π_pow (a : ℕ) : Sm a (π F ^ a) := by
  simpa using Sm.self (F := F) a

/-- Dividing by `ϖ^a`. -/
theorem exists_mul_π_pow {a b : ℕ} {t : F} (ht : Sm ((a + b : ℕ) : ℤ) t) :
    ∃ x, Sm b x ∧ π F ^ a * x = t := by
  refine ⟨t * π F ^ (-(a : ℤ)), (sm_shift (m := a) (k := b)).2 (by exact_mod_cast ht), ?_⟩
  rw [mul_comm t, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ π_ne_zero]; simp

/-- Dividing by an element of exact valuation `a`. -/
theorem exists_mul_exact {a b : ℕ} {c t : F} (hc : Sm a c) (hc' : ¬ Sm ((a : ℤ) + 1) c)
    (ht : Sm ((a + b : ℕ) : ℤ) t) : ∃ x, Sm b x ∧ c * x = t := by
  have h0 := ne_zero_of_not_sm hc'
  refine ⟨t * c⁻¹, ?_, by field_simp⟩
  rw [← sm_mul_iff hc hc', mul_assoc, inv_mul_cancel₀ h0, mul_one, add_comm]
  exact_mod_cast ht

/-- The unit `1 + ϖ^a` for `a ≥ 1`. -/
def pu (a : ℕ) : Fˣ := Units.mk0 (1 + π F ^ (a + 1)) (ne_zero_of_unit (unit_of_sm_sub_one
  (by simpa using (sm_π_pow (F := F) (a + 1)).mono (k := 1) (by omega))))

@[simp] theorem coe_pu (a : ℕ) : ((pu a : Fˣ) : F) = 1 + π F ^ (a + 1) := rfl

theorem unit_pu (a : ℕ) : vl ((pu a : Fˣ) : F) = 1 :=
  unit_of_sm_sub_one (by simpa using (sm_π_pow (F := F) (a + 1)).mono (k := 1) (by omega))

theorem pu_mem (a : ℕ) : dg (pu a : Fˣ) ∈ cong F (a + 1) :=
  dg_mem_cong (by simpa using sm_π_pow (F := F) (a + 1)) (unit_pu a)

theorem exact_pu (h2 : vl (2 : F) = 1) (a : ℕ) :
    Sm ((a + 1 : ℕ) : ℤ) (((pu a : Fˣ) : F) ^ 2 - 1) ∧
      ¬ Sm (((a + 1 : ℕ) : ℤ) + 1) (((pu a : Fˣ) : F) ^ 2 - 1) := by
  have hs : Sm 1 (π F ^ (a + 1)) := (sm_π_pow (a + 1)).mono (by omega)
  have hu : vl (2 + π F ^ (a + 1)) = 1 := unit_of_sm_sub h2 (by simpa using hs)
  have e : ((pu a : Fˣ) : F) ^ 2 - 1 = π F ^ (a + 1) * (2 + π F ^ (a + 1)) := by
    rw [coe_pu]; ring
  rw [e, sm_unit_mul_iff hu, sm_unit_mul_iff hu, ← zpow_natCast]
  exact ⟨Sm.self _, not_sm_π_zpow (by omega)⟩

theorem exact_pu_inv (h2 : vl (2 : F) = 1) (a : ℕ) :
    Sm ((a + 1 : ℕ) : ℤ) (((pu a : Fˣ) : F)⁻¹ ^ 2 - 1) ∧
      ¬ Sm (((a + 1 : ℕ) : ℤ) + 1) (((pu a : Fˣ) : F)⁻¹ ^ 2 - 1) := by
  have h0 := (pu a : Fˣ).ne_zero
  have e : ((pu a : Fˣ) : F)⁻¹ ^ 2 - 1 =
      -(((pu a : Fˣ) : F) ^ 2 - 1) * ((pu a : Fˣ) : F)⁻¹ ^ 2 := by
    generalize ((pu a : Fˣ) : F) = u at h0; field_simp; ring
  have hu := unit_pow (unit_inv (unit_pu (F := F) a)) 2
  rw [e, sm_unit_mul_iff hu, sm_unit_mul_iff hu]
  exact ⟨(exact_pu h2 a).1.neg, fun h => (exact_pu h2 a).2 (by simpa using h.neg)⟩

/-! ### Propagation by commutators -/

/-- Commutators of `dg(1 + ϖ^(a+1))` with upper elements. -/
theorem up_of_pu (h2 : vl (2 : F) = 1) {H : Subgroup (G F)} {a b : ℕ} (hb : 1 ≤ b)
    (hd : Apx H (a + 1 + 1) (dg (pu a))) (hu : Up H b) : Up H (a + 1 + b) := by
  intro t ht
  obtain ⟨x, hx, rfl⟩ := exists_mul_exact (exact_pu h2 a).1 (exact_pu h2 a).2 ht
  rw [← cm_dg_un]
  exact hd.cm (by omega) hb (pu_mem a) (un_mem_cong.2 hx) (hu x hx)

theorem lo_of_pu (h2 : vl (2 : F) = 1) {H : Subgroup (G F)} {a b : ℕ} (hb : 1 ≤ b)
    (hd : Apx H (a + 1 + 1) (dg (pu a))) (hl : Lo H b) : Lo H (a + 1 + b) := by
  intro t ht
  obtain ⟨x, hx, rfl⟩ := exists_mul_exact (exact_pu_inv h2 a).1 (exact_pu_inv h2 a).2 ht
  rw [← cm_dg_lo]
  exact hd.cm (by omega) hb (pu_mem a) (lo_mem_cong.2 hx) (hl x hx)

theorem cm_un_lo_approx {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {x y : F} (hx : Sm a x)
    (hy : Sm b y) : Sm (((a + b : ℕ) : ℤ) + 1) ((cm (un x) (lo y)) 0 0 - 1 - x * y) ∧
      Sm (((a + b : ℕ) : ℤ) + 1) ((cm (un x) (lo y)) 0 1) ∧
      Sm (((a + b : ℕ) : ℤ) + 1) ((cm (un x) (lo y)) 1 0) := by
  obtain ⟨e0, e1, e2, -⟩ := cm_un_lo x y
  rw [e0, e1, e2, show 1 + x * y + x * y * (x * y) - 1 - x * y = x * y * (x * y) by ring]
  push_cast
  exact ⟨(hx.mul hy).mul' (hx.mul hy) (by omega), (hx.mul' (hx.mul hy) (by omega)).neg,
    hy.mul' (hx.mul hy) (by omega)⟩

/-- Commutators of upper and lower elements give the diagonal part. -/
theorem dg_of_up_lo {H : Subgroup (G F)} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : Up H a)
    (hl : Lo H b) : Dg H (a + b) := by
  intro t ht
  obtain ⟨y, hy, rfl⟩ := exists_mul_π_pow ht
  have hx := sm_π_pow (F := F) a
  exact ⟨_, cm_mem_cong (un_mem_cong.2 hx) (lo_mem_cong.2 hy),
    (hu _ hx).cm ha hb (un_mem_cong.2 hx) (lo_mem_cong.2 hy) (hl y hy),
    cm_un_lo_approx ha hb hx hy⟩

/-! ### Lemma 18(a) -/

/-- **Lemma 18(a).** A subgroup containing some congruence subgroup and all commutators
`[K(a), K(b)]` contains `K(a + b)`. -/
theorem cong_le_of_cm (h2 : vl (2 : F) = 1) {H : Subgroup (G F)} {a b N : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hN : cong F N ≤ H)
    (h : ∀ x ∈ cong F a, ∀ y ∈ cong F b, cm x y ∈ H) : cong F (a + b) ≤ H := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  refine cong_le_of_up_lo_dg (by omega) hN fun n hn => ?_
  obtain ⟨c, rfl⟩ : ∃ c, n = a + 1 + c := ⟨n - (a + 1), by omega⟩
  have hc : ∀ x, Sm c x → ∀ g ∈ cong F (a + 1), Apx H (a + 1 + c + 1) (cm g (un x)) ∧
      Apx H (a + 1 + c + 1) (cm g (lo x)) := fun x hx g hg =>
    ⟨Apx.of_mem (h g hg _ (un_mem_cong.2 (hx.mono (by omega)))),
      Apx.of_mem (h g hg _ (lo_mem_cong.2 (hx.mono (by omega))))⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := exists_mul_exact (exact_pu h2 a).1 (exact_pu h2 a).2 ht
    rw [← cm_dg_un]; exact (hc x hx _ (pu_mem a)).1
  · obtain ⟨x, hx, rfl⟩ := exists_mul_exact (exact_pu_inv h2 a).1 (exact_pu_inv h2 a).2 ht
    rw [← cm_dg_lo]; exact (hc x hx _ (pu_mem a)).2
  · obtain ⟨y, hy, rfl⟩ := exists_mul_π_pow ht
    have hx := sm_π_pow (F := F) (a + 1)
    exact ⟨_, cm_mem_cong (un_mem_cong.2 hx) (lo_mem_cong.2 hy), (hc y hy _ (un_mem_cong.2 hx)).2,
      cm_un_lo_approx (by omega) (by omega) hx hy⟩

/-- **Lemma 18(a)**, lower central series: if `K(a) ≤ H 0` and `[K(a), H i] ≤ H (i+1)`,
then `K((i+1) a) ≤ H i`. -/
theorem cong_le_lowerCentral (h2 : vl (2 : F) = 1) {H : ℕ → Subgroup (G F)} {a N : ℕ}
    (ha : 1 ≤ a) (h0 : cong F a ≤ H 0) (hN : ∀ i, cong F N ≤ H i)
    (h : ∀ i, ∀ x ∈ cong F a, ∀ y ∈ H i, cm x y ∈ H (i + 1)) (i : ℕ) :
    cong F ((i + 1) * a) ≤ H i := by
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    have hpos : 1 ≤ (i + 1) * a := Nat.mul_pos (by omega) ha
    rw [show (i + 1 + 1) * a = a + (i + 1) * a by ring]
    exact cong_le_of_cm h2 ha hpos (hN _) fun x hx y hy => h i x hx y (ih hy)

/-- A homomorphism from `K(a)` to a group of nilpotency class `< i` that kills some
congruence subgroup kills `K((i+1) a)`. -/
theorem cong_le_ker_of_nilpotent (h2 : vl (2 : F) = 1) {a N i : ℕ} (ha : 1 ≤ a)
    {Q : Type*} [Group Q] (f : cong F a →* Q)
    (hf : ∀ g : cong F a, (g : G F) ∈ cong F N → f g = 1)
    (hi : (⊤ : Subgroup Q).lowerCentralSeries i = ⊥) {g : cong F a}
    (hg : (g : G F) ∈ cong F ((i + 1) * a)) : f g = 1 := by
  let H : ℕ → Subgroup (G F) := fun j =>
    (((⊤ : Subgroup Q).lowerCentralSeries j).comap f).map (cong F a).subtype
  have mem : ∀ j (x : cong F a), (x : G F) ∈ H j ↔ f x ∈ (⊤ : Subgroup Q).lowerCentralSeries j :=
    fun j x => Subgroup.mem_map_iff_mem (cong F a).subtype_injective
  have key := cong_le_lowerCentral (H := H) (N := N + a) h2 ha
    (fun x hx => (mem 0 ⟨x, hx⟩).2 (Subgroup.mem_top _))
    (fun j x hx => (mem j ⟨x, cong_anti (Nat.le_add_left a N) hx⟩).2 (by
      rw [hf _ (cong_anti (Nat.le_add_right N a) hx)]; exact one_mem _))
    (fun j x hx y hy => by
      obtain ⟨y, hy, rfl⟩ := hy
      refine (mem (j + 1) (cm ⟨x, hx⟩ y)).2 ?_
      have e : f (cm ⟨x, hx⟩ y) = cm (f ⟨x, hx⟩) (f y) := by simp [cm]
      rw [e, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hy) i hg
  have := (mem i g).1 key
  rwa [hi, Subgroup.mem_bot] at this

/-- A homomorphism from `K(a)` to an abelian group that kills some congruence subgroup
kills `K(2a)`. -/
theorem cong_le_ker_of_comm (h2 : vl (2 : F) = 1) {a N : ℕ} (ha : 1 ≤ a)
    {Q : Type*} [CommGroup Q] (f : cong F a →* Q)
    (hf : ∀ g : cong F a, (g : G F) ∈ cong F N → f g = 1) {g : cong F a}
    (hg : (g : G F) ∈ cong F (a + a)) : f g = 1 := by
  have key : cong F (a + a) ≤ f.ker.map (cong F a).subtype :=
    cong_le_of_cm (N := N + a) h2 ha ha
      (fun x hx => ⟨⟨x, cong_anti (Nat.le_add_left a N) hx⟩,
        hf _ (cong_anti (Nat.le_add_right N a) hx), rfl⟩)
      fun x hx y hy => ⟨cm ⟨x, hx⟩ ⟨y, hy⟩, by
        change f (cm ⟨x, hx⟩ ⟨y, hy⟩) = 1
        simp only [cm, map_mul, map_inv]
        rw [mul_comm (f ⟨x, hx⟩)]; simp, rfl⟩
  obtain ⟨x, hx, e⟩ := key hg
  rwa [← Subtype.ext e]

end LocalGroup

end
