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

public import QuaternionKernel.Local.Roots
public import QuaternionKernel.Local.Structure
public import QuaternionKernel.Local.Sphere

/-!
# Open subgroups and the Cartan decomposition

Every element commensurates the congruence filtration, `K` is complete for it, every element
lies in some double coset `K b^l K`, and a subgroup containing some `K(m)` and having
unbounded entries is everything.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace QuaternionKernel.Local

variable {F : Type} [Field F] [LField F]

theorem exists_msm (A : M2 F) : ∃ n : ℕ, MSm (-(n : ℤ)) A := by
  refine ⟨(-ord (A 0 0)).toNat + (-ord (A 0 1)).toNat + (-ord (A 1 0)).toNat +
    (-ord (A 1 1)).toNat, forall2 ?_ ?_ ?_ ?_⟩ <;> exact (sm_ord _).mono (by omega)

/-- Every element commensurates the congruence filtration. -/
theorem exists_conj_mem_cong (g : G F) (m : ℕ) :
    ∃ n : ℕ, ∀ h ∈ cong F n, g * h * g⁻¹ ∈ cong F m := by
  obtain ⟨c, hc⟩ := exists_msm (mat g)
  obtain ⟨d, hd⟩ := exists_msm (mat g⁻¹)
  refine ⟨m + c + d, fun h hh => ?_⟩
  rw [mem_cong]
  have e : mat (g * h * g⁻¹) - 1 = mat g * (mat h - 1) * mat g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, mat_mul_inv]; rfl
  rw [e]
  exact ((hc.mul (mem_cong.1 hh)).mul' hd (by push_cast; omega))

/-- `K` is complete for the congruence filtration. -/
theorem exists_limit_cong (f : ℕ → G F) (hK : ∀ i, f i ∈ K F)
    (hf : ∀ i, (f i)⁻¹ * f (i + 1) ∈ cong F i) : ∃ g ∈ K F, ∀ i, (f i)⁻¹ * g ∈ cong F i := by
  obtain ⟨g, hg⟩ := exists_limit_G (c := 0) f hK fun i => by
    simpa using msm_sub_of_inv_mul (hK i) (mem_cong.1 (hf i))
  have h : ∀ i, (f i)⁻¹ * g ∈ cong F i := fun i =>
    inv_mul_mem_cong_of (hK i) (by simpa using hg i)
  exact ⟨g, by simpa using mul_mem (hK 0) (cong_le_K _ (h 0)), h⟩

/-- A normal subgroup containing `K` is everything. -/
theorem eq_top_of_normal_of_K (N : Subgroup (G F)) [N.Normal] (h : K F ≤ N) : N = ⊤ :=
  eq_top_of_normal_of_un N (h (un_mem_cong.2 Sm.one))

/-! ### Cartan decomposition -/

/-- `g` lies in the double coset `K b^l K`. -/
def InDC (l : ℕ) (g : G F) : Prop := ∃ k₁ ∈ K F, ∃ k₂ ∈ K F, g = k₁ * b ^ l * k₂

theorem InDC.mul_left {l : ℕ} {g k : G F} (hk : k ∈ K F) (h : InDC l g) : InDC l (k * g) := by
  obtain ⟨k₁, h₁, k₂, h₂, rfl⟩ := h
  exact ⟨k * k₁, mul_mem hk h₁, k₂, h₂, by group⟩

theorem InDC.mul_right {l : ℕ} {g k : G F} (hk : k ∈ K F) (h : InDC l g) : InDC l (g * k) := by
  obtain ⟨k₁, h₁, k₂, h₂, rfl⟩ := h
  exact ⟨k₁, h₁, k₂ * k, mul_mem h₂ hk, by group⟩

theorem exists_inDC_dg {a : Fˣ} (ha : ¬ Sm 1 (a : F)) : ∃ l, InDC l (dg a) := by
  have h0 : ord (a : F) ≤ 0 := by rw [sm_iff a.ne_zero] at ha; omega
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ord (a : F) = -l := ⟨(-ord (a : F)).toNat, by omega⟩
  have hu : vl (((πu ^ l) * a : Fˣ) : F) = 1 := by
    refine vl_eq_one_iff.2 ⟨Units.ne_zero _, ?_⟩
    rw [Units.val_mul, Units.val_pow_eq_pow_val, coe_πu,
      ord_mul (pow_ne_zero _ π_ne_zero) a.ne_zero, ord_pow, ord_π, hl]
    ring
  refine ⟨l, wl, wl_mem_K, wl⁻¹ * dg (πu ^ l * a), mul_mem (inv_mem wl_mem_K) (dg_mem_K hu), ?_⟩
  rw [← mul_assoc, b_pow, wl_mul_dg_mul_inv, ← map_mul, inv_mul_cancel_left]

theorem exists_inDC_max00 {g : G F} (h1 : vl (g 0 1) ≤ vl (g 0 0))
    (h2 : vl (g 1 0) ≤ vl (g 0 0)) (h3 : vl (g 1 1) ≤ vl (g 0 0)) : ∃ l, InDC l g := by
  have ha : ¬ Sm 1 (g 0 0) := fun H => by
    have H' := fun x (hx : vl x ≤ vl (g 0 0)) => H.of_vl_le hx
    have := (H.mul' (H' _ h3) (m := 1) (by omega)).sub
      ((H' _ h1).mul' (H' _ h2) (m := 1) (by omega))
    rw [det_eq] at this; exact not_sm_one_one this
  have hne : g 0 0 ≠ 0 := ne_zero_of_not_sm ha
  let a : Fˣ := Units.mk0 _ hne
  have hl : lo (g 1 0 / g 0 0) ∈ K F := lo_mem_cong.2 (sm_div_of_vl_le h2)
  have hu : un (g 0 1 / g 0 0) ∈ K F := un_mem_cong.2 (sm_div_of_vl_le h1)
  have e : lo (g 1 0 / g 0 0) * dg a * un (g 0 1 / g 0 0) = g := by
    have hd := det_eq g
    apply ext2 <;> simp [a] <;> field_simp
    linear_combination -hd
  obtain ⟨l, hl'⟩ := exists_inDC_dg (a := a) ha
  exact ⟨l, e ▸ (hl'.mul_left hl).mul_right hu⟩

theorem exists_inDC_max0 {g : G F} (j : Fin 2) (hmax : ∀ i k, vl (g i k) ≤ vl (g 0 j)) :
    ∃ l, InDC l g := by
  fin_cases j
  · exact exists_inDC_max00 (hmax 0 1) (hmax 1 0) (hmax 1 1)
  · obtain ⟨l, hl⟩ := exists_inDC_max00 (g := g * wl)
      (by simpa using hmax 0 0) (by simpa using hmax 1 1) (by simpa using hmax 1 0)
    exact ⟨l, by simpa using hl.mul_right (inv_mem wl_mem_K)⟩

/-- **Cartan decomposition.** `SL₂(F)` is the union of the double cosets `K b^l K`. -/
theorem exists_inDC (g : G F) : ∃ l, InDC l g := by
  obtain ⟨⟨i, j⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun ij => vl (g ij.1 ij.2)) Finset.univ_nonempty
  have hmax' : ∀ k l, vl (g k l) ≤ vl (g i j) := fun k l => hmax (k, l) (Finset.mem_univ _)
  fin_cases i
  · exact exists_inDC_max0 j hmax'
  · obtain ⟨l, hl⟩ := exists_inDC_max0 (g := wl * g) j fun k l => by
      fin_cases k
      · simpa using hmax' 1 l
      · simpa using hmax' 0 l
    exact ⟨l, by simpa using hl.mul_left (inv_mem wl_mem_K)⟩

/-- Every point of `SL₂(F)/K` lies on some sphere. -/
theorem exists_mem_sphere (y : G F ⧸ K F) : ∃ l, y ∈ sphere F l := by
  induction y using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨l, k₁, h₁, k₂, h₂, rfl⟩ := exists_inDC g
    exact ⟨l, k₁, h₁, QuotientGroup.mk_mul_of_mem _ h₂⟩

/-! ### Unbounded open subgroups -/

/-- A subgroup containing `K(m)` and some `diag(a, a⁻¹)` with `a` non-integral is everything. -/
theorem eq_top_of_dg_mem' {H : Subgroup (G F)} {m : ℕ} (hK : cong F m ≤ H) {a : Fˣ}
    (ha : 1 < vl (a : F)) (hd : dg a ∈ H) : H = ⊤ := by
  have hpow : ∀ n : ℕ, dg (a ^ n) ∈ H := fun n => by rw [map_pow]; exact pow_mem hd n
  refine eq_top_of_un_lo (fun x => ?_) (fun x => ?_)
  · obtain ⟨n, hn⟩ := exists_inv_pow_mul_sm ha x m
    have h1 : un (((a ^ n : Fˣ) : F)⁻¹ ^ 2 * x) ∈ H := hK (un_mem_cong.2 (by simpa using hn))
    have h2 := mul_mem (mul_mem (hpow n) h1) (inv_mem (hpow n))
    rwa [dg_mul_un_mul_inv, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (a ^ n).ne_zero, one_pow,
      one_mul] at h2
  · obtain ⟨n, hn⟩ := exists_inv_pow_mul_sm ha x m
    have h1 : lo (((a ^ n : Fˣ) : F)⁻¹ ^ 2 * x) ∈ H := hK (lo_mem_cong.2 (by simpa using hn))
    have h2 := mul_mem (mul_mem (inv_mem (hpow n)) h1) (hpow n)
    have e := dg_mul_lo_mul_inv (a ^ n)⁻¹ (((a ^ n : Fˣ) : F)⁻¹ ^ 2 * x)
    rw [map_inv, inv_inv, Units.val_inv_eq_inv_val, inv_inv, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (a ^ n).ne_zero, one_pow, one_mul] at e
    rwa [e] at h2

theorem msm_b_pow (l : ℕ) : MSm (-(l : ℤ)) (mat (b ^ l : G F)) := by
  rw [b_pow]
  refine forall2 ?_ (Sm.zero _) (Sm.zero _) ?_
  · change Sm _ ((πu ^ l : Fˣ) : F)
    rw [Units.val_pow_eq_pow_val, coe_πu, sm_iff (pow_ne_zero _ π_ne_zero), ord_pow, ord_π]
    omega
  · change Sm _ ((dg (πu ^ l) : G F) 1 1)
    rw [dg_11, Units.val_pow_eq_pow_val, coe_πu,
      sm_iff (inv_ne_zero (pow_ne_zero _ π_ne_zero)), ord_inv, ord_pow, ord_π]
    omega

theorem InDC.msm {l : ℕ} {g : G F} (h : InDC l g) : MSm (-(l : ℤ)) (mat g) := by
  obtain ⟨k₁, h₁, k₂, h₂, rfl⟩ := h
  exact ((msm_of_mem_cong h₁).mul' (msm_b_pow l) (m := -l) (by omega)).mul'
    (msm_of_mem_cong h₂) (by omega)

/-- `un a * lo (-a⁻¹) * un a = antidiag(a, -a⁻¹)`. -/
theorem un_lo_un_eq {a : Fˣ} : un (a : F) * lo (-(a : F)⁻¹) * un (a : F) = dg a * wl := by
  apply ext2 <;> simp

/-- A subgroup containing `K(m)` and all `lo(y)` with `y ∈ ϖ^(-(m+1)) O` is everything. -/
theorem eq_top_of_lo_mem {H : Subgroup (G F)} {m : ℕ} (hK : cong F m ≤ H)
    (hlo : ∀ y, Sm (-(m : ℤ) - 1) y → lo y ∈ H) : H = ⊤ := by
  have hw : ∀ n : ℕ, m ≤ n → n ≤ m + 1 → dg (πu ^ n) * wl ∈ H := fun n h1 h2 => by
    rw [← un_lo_un_eq]
    have hu : un ((πu ^ n : Fˣ) : F) ∈ H := by
      refine hK (un_mem_cong.2 ?_)
      rw [Units.val_pow_eq_pow_val, coe_πu, ← zpow_natCast]
      exact (Sm.self _).mono (by omega)
    refine mul_mem (mul_mem hu (hlo _ ?_)) hu
    rw [Units.val_pow_eq_pow_val, coe_πu, ← zpow_natCast, ← zpow_neg]
    exact ((Sm.self _).mono (by omega)).neg
  have hd : dg (πu⁻¹ : Fˣ) ∈ H := by
    have := mul_mem (hw m le_rfl (by omega)) (inv_mem (hw (m + 1) (by omega) le_rfl))
    have e : dg (πu ^ m) * wl * (dg (πu ^ (m + 1)) * wl)⁻¹ = dg (πu⁻¹ : Fˣ) := by
      rw [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left, ← map_inv, ← map_mul, pow_succ,
      _root_.mul_inv_rev, mul_comm πu⁻¹, mul_inv_cancel_left]
    rwa [e] at this
  refine eq_top_of_dg_mem' hK ?_ hd
  rw [one_lt_vl_iff, Units.val_inv_eq_inv_val, coe_πu, ← zpow_neg_one]
  exact not_sm_π_zpow (by omega)

/-- A subgroup containing `K(m)` and an element of `K b^l K` with `l > m` is everything. -/
theorem eq_top_of_inDC {H : Subgroup (G F)} {m l : ℕ} (hK : cong F m ≤ H) (hl : m < l)
    {g : G F} (hg : g ∈ H) (hDC : InDC l g) : H = ⊤ := by
  obtain ⟨k₁, h₁, k₂, h₂, rfl⟩ := hDC
  let H' : Subgroup (G F) := H.comap (MulAut.conj k₁).toMonoidHom
  have mem : ∀ x, x ∈ H' ↔ k₁ * x * k₁⁻¹ ∈ H := fun _ => Iff.rfl
  have top : H' = ⊤ := by
    refine eq_top_of_lo_mem (m := m) (fun x hx => (mem x).2 (hK (conj_mem_cong h₁ hx)))
      fun y hy => (mem _).2 ?_
    have h0 : (b ^ l)⁻¹ * lo y * b ^ l ∈ cong F m :=
      (bconj_mem_cong_iff l _).2 ⟨by simp, by simp, by simpa using hy.mono (by omega), by simp⟩
    have h3 : k₂⁻¹ * ((b ^ l)⁻¹ * lo y * b ^ l) * k₂ ∈ H :=
      hK (by simpa using conj_mem_cong (inv_mem h₂) h0)
    convert mul_mem (mul_mem hg h3) (inv_mem hg) using 1
    group
  refine eq_top_iff.2 fun x _ => ?_
  have : k₁⁻¹ * x * k₁ ∈ H' := top ▸ Subgroup.mem_top _
  rw [mem] at this
  convert this using 1
  group

/-- **No proper open unbounded subgroup.** A subgroup of `SL₂(F)` that contains some
congruence subgroup and whose elements have unbounded entries is everything. -/
theorem eq_top_of_unbounded {H : Subgroup (G F)} {m : ℕ} (hK : cong F m ≤ H)
    (hH : ∀ n : ℕ, ∃ g ∈ H, ¬ MSm (-(n : ℤ)) (mat g)) : H = ⊤ := by
  obtain ⟨g, hg, hn⟩ := hH m
  obtain ⟨l, hl⟩ := exists_inDC g
  refine eq_top_of_inDC hK (l := l) ?_ hg hl
  by_contra h
  exact hn (hl.msm.mono (by omega))

/-- Every proper subgroup containing a congruence subgroup is bounded. -/
theorem bounded_of_ne_top {H : Subgroup (G F)} {m : ℕ} (hK : cong F m ≤ H) (hH : H ≠ ⊤) :
    ∃ n : ℕ, ∀ g ∈ H, MSm (-(n : ℤ)) (mat g) := by
  by_contra h
  refine hH (eq_top_of_unbounded hK fun n => ?_)
  by_contra h'
  exact h ⟨n, fun g hg => by_contra fun hn => h' ⟨g, hg, hn⟩⟩

/-- A subgroup containing `K(m)` and meeting infinitely many cosets of `K` is everything. -/
theorem eq_top_of_infinite_image {H : Subgroup (G F)} {m : ℕ} (hK : cong F m ≤ H)
    (hH : ((QuotientGroup.mk : G F → G F ⧸ K F) '' H).Infinite) : H = ⊤ := by
  by_contra hne
  refine hH ((Set.finite_iUnion fun l : Fin (m + 1) => finite_sphere (F := F) l).subset ?_)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨l, hl⟩ := exists_inDC g
  by_cases hln : l ≤ m
  · obtain ⟨k₁, h₁, k₂, h₂, rfl⟩ := hl
    exact Set.mem_iUnion.2 ⟨⟨l, by omega⟩, k₁, h₁, QuotientGroup.mk_mul_of_mem _ h₂⟩
  · exact absurd (eq_top_of_inDC hK (not_le.1 hln) hg hl) hne

end QuaternionKernel.Local

end
