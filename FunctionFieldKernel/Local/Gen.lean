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

public import FunctionFieldKernel.Local.Comm
public import FunctionFieldKernel.Local.Open
public import FunctionFieldKernel.Abelian.Window

/-!
# Generation by commutators with a shallow element (Lemma 18(b))

For a shallow `dg w`, at most `4 q` commutators `[dg w, z]` with `z ∈ K(1)` generate `K(2)`
modulo any deeper congruence subgroup. We also instantiate the local data of the window.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace LocalGroup

variable {F : Type} [Field F] [LField F]

/-- The leading digit of `x ∈ ϖ^n O`. -/
theorem exists_digit {n : ℕ} {x : F} (hx : Sm n x) :
    ∃ r : Res F, Sm ((n : ℤ) + 1) (lift r * π F ^ n - x) := by
  obtain ⟨y, hy, rfl⟩ := exists_mul_π_pow (a := n) (b := 0) (t := x) (by simpa using hx)
  have hy0 : Sm 0 y := by simpa using hy
  refine ⟨red y, ?_⟩
  have h := (red_eq_iff (sm_lift (red y)) hy0).1 (red_lift _)
  rw [mul_comm (π F ^ n), ← sub_mul, add_comm]
  exact h.mul (sm_π_pow n)

theorem sm_digit (n : ℕ) (r : Res F) : Sm n (lift r * π F ^ n) :=
  (sm_lift r).mul' (sm_π_pow n) (by omega)

theorem up_of_digits {H : Subgroup (G F)} {n : ℕ}
    (h : ∀ r : Res F, un (lift r * π F ^ n) ∈ H) : Up H n := fun x hx => by
  obtain ⟨r, hr⟩ := exists_digit hx
  exact ⟨_, h r, msm_sub_iff.2 (by simpa using hr)⟩

theorem lo_of_digits {H : Subgroup (G F)} {n : ℕ}
    (h : ∀ r : Res F, lo (lift r * π F ^ n) ∈ H) : Lo H n := fun x hx => by
  obtain ⟨r, hr⟩ := exists_digit hx
  exact ⟨_, h r, msm_sub_iff.2 (by simpa using hr)⟩

/-- `[up(ϖ), lo(ϖ)] ≡ dg(1 + ϖ²)` modulo `K(3)`. -/
theorem msm_g0 : MSm ((2 + 1 : ℕ) : ℤ) (mat (cm (un (π F ^ 1)) (lo (π F ^ 1))) - mat (dg (pu 1))) := by
  have h1 := sm_π_pow (F := F) 1
  obtain ⟨e0, e1, e2⟩ := cm_un_lo_approx (a := 1) (b := 1) le_rfl le_rfl h1 h1
  have hg := mem_cong.1 (cm_mem_cong (un_mem_cong.2 h1) (lo_mem_cong.2 h1))
  have hd := mem_cong.1 (pu_mem (F := F) 1)
  have d0 : (dg (pu 1) : G F) 0 0 - 1 = π F ^ 1 * π F ^ 1 := by rw [dg_00, coe_pu]; ring
  rw [← d0] at e0
  have e3 := (((sm_trace' hg).sub (sm_trace' hd)).mono (k := ((1 + 1 : ℕ) : ℤ) + 1)
    (by norm_num)).sub e0
  refine msm_sub_iff.2 ⟨?_, ?_, ?_, ?_⟩
  · convert e0 using 1 <;> first | rfl | ring
  · simpa using e1
  · simpa using e2
  · convert e3 using 1 <;> first | rfl | ring

/-- Propagation from the first two levels. -/
theorem up_lo_of_base (h2 : vl (2 : F) = 1) {H : Subgroup (G F)}
    (h1 : Up H 1 ∧ Lo H 1) (h2' : Up H 2 ∧ Lo H 2) (n : ℕ) (hn : 1 ≤ n) : Up H n ∧ Lo H n := by
  have hd : Apx H (1 + 1 + 1) (dg (pu 1)) :=
    ((h1.1 _ (sm_π_pow 1)).cm le_rfl le_rfl (un_mem_cong.2 (sm_π_pow 1))
      (lo_mem_cong.2 (sm_π_pow 1)) (h1.2 _ (sm_π_pow 1))).of_msm msm_g0
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | n
    · omega
    · exact h1
    · exact h2'
    · obtain ⟨u, l⟩ := ih (n + 1) (by omega) (by omega)
      rw [show n + 1 + 1 + 1 = 1 + 1 + (n + 1) by omega]
      exact ⟨up_of_pu h2 (by omega) hd u, lo_of_pu h2 (by omega) hd l⟩

theorem cong_two_le (h2 : vl (2 : F) = 1) {H : Subgroup (G F)} {N : ℕ} (hN : cong F N ≤ H)
    (h1 : Up H 1 ∧ Lo H 1) (h2' : Up H 2 ∧ Lo H 2) : cong F 2 ≤ H := by
  refine cong_le_of_up_lo_dg (by omega) hN fun n hn => ?_
  obtain ⟨u, l⟩ := up_lo_of_base h2 h1 h2' n (by omega)
  refine ⟨u, l, ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = 1 + c := ⟨n - 1, by omega⟩
  exact dg_of_up_lo le_rfl (by omega) h1.1 (up_lo_of_base h2 h1 h2' c (by omega)).2

/-- **Lemma 18(b).** -/
theorem exists_gen (h2 : vl (2 : F) = 1) {w : Fˣ} (hw : vl (w : F) = 1)
    (hs : vl ((w : F) ^ 2 - 1) = 1) :
    ∃ Zs : Finset (G F), Zs.card ≤ 4 * q F ∧ (∀ z ∈ Zs, z ∈ cong F 1) ∧
      ∀ (H : Subgroup (G F)) (N : ℕ), cong F N ≤ H → (∀ z ∈ Zs, cm (dg w) z ∈ H) →
        cong F 2 ≤ H := by
  classical
  have h0 := w.ne_zero
  have hs0 := ne_zero_of_unit hs
  have e : (w : F)⁻¹ ^ 2 - 1 = -((w : F) ^ 2 - 1) * (w : F)⁻¹ ^ 2 := by field_simp; ring
  have hs' : vl ((w : F)⁻¹ ^ 2 - 1) = 1 := by
    rw [e]; exact unit_mul (by rwa [Valuation.map_neg]) (unit_pow (unit_inv hw) 2)
  have hs0' := ne_zero_of_unit hs'
  let Z : Res F × Fin 2 × Bool → G F := fun p =>
    if p.2.2 then un (lift p.1 * π F ^ (p.2.1.1 + 1) * ((w : F) ^ 2 - 1)⁻¹)
    else lo (lift p.1 * π F ^ (p.2.1.1 + 1) * ((w : F)⁻¹ ^ 2 - 1)⁻¹)
  refine ⟨Finset.univ.image Z, ?_, fun z hz => ?_, fun H N hN hH => ?_⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    simp [card_res]; ring
  · obtain ⟨⟨r, i, c⟩, -, rfl⟩ := Finset.mem_image.1 hz
    have hd : Sm ((1 : ℕ) : ℤ) (lift r * π F ^ (i.1 + 1)) :=
      (sm_digit _ r).mono (by exact_mod_cast Nat.le_add_left 1 i.1)
    cases c
    · exact lo_mem_cong.2 ((sm_unit_mul_iff (unit_inv hs')).2 hd)
    · exact un_mem_cong.2 ((sm_unit_mul_iff (unit_inv hs)).2 hd)
  · have base : ∀ i : Fin 2, Up H (i.1 + 1) ∧ Lo H (i.1 + 1) := fun i => by
      refine ⟨up_of_digits fun r => ?_, lo_of_digits fun r => ?_⟩
      · have := hH _ (Finset.mem_image_of_mem Z (Finset.mem_univ (r, i, true)))
        simp only [Z, ↓reduceIte, cm_dg_un] at this
        rwa [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one] at this
      · have := hH _ (Finset.mem_image_of_mem Z (Finset.mem_univ (r, i, false)))
        simp only [Z, Bool.false_eq_true, ↓reduceIte, cm_dg_lo] at this
        rwa [mul_comm, mul_assoc, inv_mul_cancel₀ hs0', mul_one] at this
    exact cong_two_le h2 hN (base 0) (base 1)

theorem cm_conj {Γ : Type*} [Group Γ] (k x y : Γ) :
    cm (k * x * k⁻¹) (k * y * k⁻¹) = k * cm x y * k⁻¹ := by unfold cm; group

/-- **Lemma 18(b)** for any shallow element. -/
theorem Shal.exists_gen (h2 : vl (2 : F) = 1) {s : G F} (hs : Shal s) :
    ∃ Zs : Finset (G F), Zs.card ≤ 4 * q F ∧ (∀ z ∈ Zs, z ∈ cong F 1) ∧
      ∀ (H : Subgroup (G F)) (N : ℕ), cong F N ≤ H → (∀ z ∈ Zs, cm s z ∈ H) →
        cong F 2 ≤ H := by
  classical
  obtain ⟨k, hk, w, hw, h, rfl⟩ := hs
  obtain ⟨Zs, hc, hz, hgen⟩ := LocalGroup.exists_gen h2 hw h
  refine ⟨Zs.image fun z => k * z * k⁻¹, Finset.card_image_le.trans hc, fun z hz' => ?_,
    fun H N hN hH g hg => ?_⟩
  · obtain ⟨z, hz1, rfl⟩ := Finset.mem_image.1 hz'
    exact conj_mem_cong hk (hz z hz1)
  · have := hgen (H.comap (MulAut.conj k).toMonoidHom) N
      (fun x hx => hN (conj_mem_cong hk hx))
      (fun z hz1 => by
        change k * cm (dg w) z * k⁻¹ ∈ H
        rw [← cm_conj]; exact hH _ (Finset.mem_image_of_mem _ hz1))
      (x := k⁻¹ * g * k) (by simpa using conj_mem_cong (inv_mem hk) hg)
    change k * (k⁻¹ * g * k) * k⁻¹ ∈ H at this
    simpa [mul_assoc] using this

/-! ### The local data of the window -/

variable (F) in
/-- The union of the double cosets `K b^i K` for `i ≤ n`. -/
def ball (n : ℕ) : Set (G F) := {g | ∃ i ≤ n, InDC i g}

theorem msm_inv {k : ℤ} {g : G F} (h : MSm k (mat g)) : MSm k (mat g⁻¹) := by
  refine forall2 ?_ ?_ ?_ ?_
  · change Sm k ((g⁻¹) 0 0); rw [inv_00]; exact h 1 1
  · change Sm k ((g⁻¹) 0 1); rw [inv_01]; exact (h 0 1).neg
  · change Sm k ((g⁻¹) 1 0); rw [inv_10]; exact (h 1 0).neg
  · change Sm k ((g⁻¹) 1 1); rw [inv_11]; exact h 0 0

theorem conj_mem_cong_of_msm {m n : ℕ} {g h : G F} (hg : MSm (-(n : ℤ)) (mat g))
    (hh : h ∈ cong F (m + 2 * n)) : g * h * g⁻¹ ∈ cong F m := by
  rw [mem_cong]
  have e : mat (g * h * g⁻¹) - 1 = mat g * (mat h - 1) * mat g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, mat_mul_inv]; rfl
  rw [e]
  exact (hg.mul (mem_cong.1 hh)).mul' (msm_inv hg) (by push_cast; omega)

theorem msm_of_mem_ball {n : ℕ} {g : G F} (hg : g ∈ ball F n) : MSm (-(n : ℤ)) (mat g) := by
  obtain ⟨i, hi, h⟩ := hg
  exact h.msm.mono (by omega)

theorem mem_ball_of_msm {n : ℕ} {g : G F} (hg : MSm (-(n : ℤ)) (mat g)) : g ∈ ball F n := by
  obtain ⟨i, hi⟩ := exists_inDC g
  refine ⟨i, ?_, hi⟩
  obtain ⟨k₁, h₁, k₂, h₂, rfl⟩ := hi
  have hb : MSm (-(n : ℤ)) (mat (b ^ i : G F)) := by
    have e : (b ^ i : G F) = k₁⁻¹ * (k₁ * b ^ i * k₂) * k₂⁻¹ := by group
    rw [e]
    exact ((msm_of_mem_cong (inv_mem h₁)).mul' hg (m := -n) (by omega)).mul'
      (msm_of_mem_cong (inv_mem h₂)) (by omega)
  have h11 : Sm (-(n : ℤ)) ((b ^ i : G F) 1 1) := hb 1 1
  rw [b_pow, dg_11, Units.val_pow_eq_pow_val, coe_πu,
    sm_iff (inv_ne_zero (pow_ne_zero _ π_ne_zero)), ord_inv, ord_pow, ord_π] at h11
  omega

theorem one_lt_vl_πu_inv_pow {i : ℕ} (hi : 1 ≤ i) : 1 < vl (((πu ^ i)⁻¹ : Fˣ) : F) := by
  rw [one_lt_vl_iff, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, coe_πu,
    ← zpow_natCast, ← zpow_neg]
  exact not_sm_π_zpow (by omega)

/-- `dg(1 + ϖ^(m+1))` normally generates `SL₂(F)`. -/
theorem eq_top_of_normal_of_pu (h2 : vl (2 : F) = 1) (N : Subgroup (G F)) [hN : N.Normal] (m : ℕ)
    (h : dg (pu m : Fˣ) ∈ N) : N = ⊤ := by
  have hne := ne_zero_of_not_sm (exact_pu h2 m).2
  have hc : cm (dg (pu m : Fˣ)) (un 1) ∈ N := by
    have e : cm (dg (pu m : Fˣ)) (un 1) = dg (pu m) * (un 1 * (dg (pu m))⁻¹ * (un 1)⁻¹) := by
      unfold cm; group
    rw [e]; exact mul_mem h (hN.conj_mem _ (inv_mem h) _)
  rw [cm_dg_un, mul_one] at hc
  refine (normal_eq_top_or N).resolve_right fun h' => ?_
  rcases h' _ hc with e | e <;> have := congrArg (fun g : G F => g 0 1) e
  · exact hne this
  · change _ = -(0 : F) at this
    exact hne (by simpa using this)

variable (F) in
/-- The local data of the window for `SL₂(F)`. -/
def loc (h2 : vl (2 : F) = 1) : AbelianLayer.Loc (G F) where
  C := cong F
  anti _ _ h := cong_anti h
  conj _ _ hk _ hg := by simpa using conj_mem_cong (inv_mem hk) hg
  b := b
  ball := ball F
  ball_mono _ _ h _ := fun ⟨i, hi, g⟩ => ⟨i, hi.trans h, g⟩
  ball_mul _ _ hk _ := fun ⟨i, hi, g⟩ => ⟨i, hi, g.mul_left hk⟩
  one_mem := ⟨0, le_rfl, 1, one_mem _, 1, one_mem _, by simp⟩
  step n g hg := mem_ball_of_msm (by
    have hb : MSm (-((1 : ℕ) : ℤ)) (mat (b : G F)) := by simpa using msm_b_pow (F := F) 1
    exact hb.mul' (msm_of_mem_ball hg) (by push_cast; omega))
  exhaust g := let ⟨i, hi⟩ := exists_inDC g; ⟨i, i, le_rfl, hi⟩
  decomp _ _ h := h
  mk_ball _ i hi k₁ h₁ k₂ h₂ := ⟨i, hi, k₁, h₁, k₂, h₂, rfl⟩
  inter _ _ _ _ hg _ hh := by
    simpa using conj_mem_cong_of_msm (msm_inv (msm_of_mem_ball hg)) hh
  cover m := let ⟨T, _, h1, h2⟩ := exists_cover (relIndex_cong_le (F := F) m).1; ⟨T, h1, h2⟩
  top_of_pow N m i hN hi hb := eq_top_of_dg_mem' hN (one_lt_vl_πu_inv_pow hi)
    (by rw [map_inv, ← b_pow]; exact inv_mem hb)
  tor m := ⟨dg (pu m), cong_anti (Nat.le_succ m) (pu_mem m), Commute.map (Commute.all _ _) dg,
    fun N hN h => eq_top_of_normal_of_pu h2 N m h⟩

/-- A shallow element, times an element commuting with the local group, satisfies the
generation hypothesis of Lemma 20(d). -/
theorem Shal.generates (h2 : vl (2 : F) = 1) {A : Type*} [Group A] {ι : G F →* A}
    {Kc R : Subgroup A} (P : AbelianLayer.Amb (loc F h2) ι Kc R) {s : G F} (hs : Shal s) {r : A}
    (hr : r ∈ R) : AbelianLayer.Seed.Generates (loc F h2) ι Kc 2 (4 * q F) (ι s * r) := by
  classical
  obtain ⟨Zs, hc, hz, hgen⟩ := hs.exists_gen h2
  have hsK : s ∈ K F := by
    obtain ⟨k, hk, w, hw, -, rfl⟩ := hs
    exact mul_mem (mul_mem hk (dg_mem_K hw)) (inv_mem hk)
  refine ⟨mul_mem (P.lift s hsK) (P.le hr), Zs.image ι, Finset.card_image_le.trans hc,
    fun z hz' => ?_, fun N m hN hc' g hg => ?_⟩
  · obtain ⟨z, hz1, rfl⟩ := Finset.mem_image.1 hz'
    exact P.lift z (cong_le_K _ (hz z hz1))
  · refine hgen (N.comap ι) m hN (fun z hz1 => ?_) hg
    have := hc' _ (Finset.mem_image_of_mem ι hz1)
    have e : AbelianLayer.comm (ι s * r) (ι z) = ι (cm s z) := by
      have : r * ι z * r⁻¹ = ι z := by rw [← (P.comm r hr z).eq, mul_inv_cancel_right]
      calc AbelianLayer.comm (ι s * r) (ι z) = ι s * (r * ι z * r⁻¹) * (ι s)⁻¹ * (ι z)⁻¹ := by
            unfold AbelianLayer.comm; group
        _ = _ := by rw [this]; simp [cm]
    rwa [e] at this

end LocalGroup

end
