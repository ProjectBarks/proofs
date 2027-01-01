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

public import TernaryKernel.Measure.Moved

/-! # Discreteness and cocompactness of `Γ` in `G(ℚ_p)` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib

open CoreLib OrbitLib TernaryKernel Finset
open scoped Matrix

noncomputable section

variable {Z : Setup}

/-! ### Integrality -/

variable (Z) in
/-- `G(ℚ) → G(ℚ_p)`. -/
abbrev toP : Z.G →* Z.Gloc Z.p := mapSU (algebraMap ℚ (Kv Z.p))

theorem mat_toP (g : Z.G) : mat (toP Z g) = (mat g).map (Z.loc Z.p) := rfl

theorem loc_cz (v : Place) (z : QA ℤ Z.δ) : Z.loc v (cz z) = cl z :=
  QuadraticAlgebra.ext (by simp) (by simp)

theorem mv_loc_cz (v : Place) (z : ZV Z.δ) : mv (Z.loc v) (mv cz z) = mv cl z :=
  funext fun i ↦ loc_cz v (z i)

theorem loc_h (v : Place) (u w : Vec Z) :
    Z.loc v ((fm Z).h u w) = (form (Kv v) Z.δ Z.b₁ Z.b₂).h (mv (Z.loc v) u) (mv (Z.loc v) w) :=
  map_h _ u w

theorem loc_frm (v : Place) (u w : Vec Z) :
    (frm (fm Z) u w).map (Z.loc v) =
      frm (form (Kv v) Z.δ Z.b₁ Z.b₂) (mv (Z.loc v) u) (mv (Z.loc v) w) :=
  map_frm _ u w

theorem isZ_of {z : Z.K} (h : ∀ v : Place, QDp 0 (Z.loc v z)) : IsZ z := by
  obtain ⟨a, ha⟩ := exists_int_of_vdeep (q := z.re) fun v ↦ by simpa using (h v).1
  obtain ⟨b, hb⟩ := exists_int_of_vdeep (q := z.im) fun v ↦ by simpa using (h v).2
  exact ⟨a, b, QuadraticAlgebra.ext ha.symm hb.symm⟩

theorem exists_nat_of_isZ {q : ℚ} (hq : 0 ≤ q) (h : IsZ (sc q : Z.K)) : ∃ n : ℕ, q = n := by
  obtain ⟨a, b, e⟩ := h
  have : q = a := congrArg QuadraticAlgebra.re e
  subst this
  have ha : 0 ≤ a := by exact_mod_cast hq
  exact ⟨a.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg ha]⟩

theorem nat_cancel {m : ℕ} (hm : m ≠ 0) {x y : Z.K} (h : (m : Z.K) * x = (m : Z.K) * y) :
    x = y := sc_cancel (Nat.cast_ne_zero.2 hm) (by rwa [sc_nat])

theorem reg_loc (v : Place) (x y : Z.Kloc v)
    (h : (Z.b₁ : Z.Kloc v) * Z.b₂ * x = (Z.b₁ : Z.Kloc v) * Z.b₂ * y) : x = y := by
  rw [← Nat.cast_mul] at h
  exact nat_cancel_loc (Nat.mul_ne_zero Z.pos.2.1.ne' Z.pos.2.2.ne') h

/-- `u` is integral outside `p`. -/
def Out (u : Vec Z) : Prop := ∀ w : Place, w ≠ Z.p → VD 0 (mv (Z.loc w) u)

/-- `u` lies in the lattice that is `g O³` at `p` and `O³` elsewhere. -/
def InL (g : Z.Gloc Z.p) (u : Vec Z) : Prop := Out u ∧ VD 0 (mat g⁻¹ *ᵥ mv (Z.loc Z.p) u)

theorem InL.isZ {g : Z.Gloc Z.p} {u w : Vec Z} (hu : InL g u) (hw : InL g w) :
    IsZ ((fm Z).h u w) := isZ_of fun v ↦ by
  rw [loc_h]
  by_cases hv : v = Z.p
  · subst hv
    rw [← (inSU_mat g⁻¹).2.h_mulVec]; exact qdp_h hu.2 hw.2
  · exact qdp_h (hu.1 v hv) (hw.1 v hv)

theorem InL.out {g : Z.Gloc Z.p} {u w : Vec Z} (hu : InL g u) (hw : InL g w) {v : Place}
    (hv : v ≠ Z.p) : LDp 0 ((frm (fm Z) u w).map (Z.loc v)) := by
  rw [loc_frm]; exact ldp_frm (hu.1 v hv) (hw.1 v hv)

theorem InL.inn {g : Z.Gloc Z.p} {u w : Vec Z} (hu : InL g u) (hw : InL g w) :
    LDp 0 (mat g⁻¹ * (frm (fm Z) u w).map (Z.loc Z.p)) := by
  rw [loc_frm, frm_mul' (reg_loc Z.p)]; exact ldp_frm hu.2 hw.2

/-! ### Short pairs -/

/-- `z / n`. -/
def dv (n : ℕ) (z : ZV Z.δ) : Vec Z := (sc (n : ℚ)⁻¹ : Z.K) • mv cz z

theorem nat_smul_dv {n : ℕ} (hn : n ≠ 0) (z : ZV Z.δ) : (n : Z.K) • dv n z = mv cz z := by
  rw [dv, smul_smul, ← sc_nat, sc, sc, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn),
    map_one, one_smul]

theorem dv_inj {n : ℕ} (hn : n ≠ 0) : Function.Injective (dv (Z := Z) n) := fun a b h ↦ by
  have := congrArg ((n : Z.K) • ·) h
  simp only [nat_smul_dv hn] at this
  ext i
  · exact Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.re (congrFun this i))
  · exact Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.im (congrFun this i))

theorem nr_nat_smul (n : ℕ) (u : Vec Z) : nr ((n : Z.K) • u) = (n * n) * nr u := by
  simp only [nr, Pi.smul_apply, smul_eq_mul, norm_nat_mul]; ring

theorem nr_le {u : Vec Z} {C : ℚ} (h : ∀ i, (u i).norm ≤ C) :
    nr u ≤ (1 + Z.b₁ + Z.b₂) * C := by
  have := h 0; have := h 1; have := h 2
  unfold nr
  nlinarith [(Nat.cast_nonneg Z.b₁ : (0:ℚ) ≤ Z.b₁), (Nat.cast_nonneg Z.b₂ : (0:ℚ) ≤ Z.b₂)]

theorem nr_dv_le {n B : ℕ} (hn : n ≠ 0) {z : ZV Z.δ}
    (h : ∀ i, |(z i).re| ≤ B * n ∧ |(z i).im| ≤ B * n) :
    nr (dv (Z := Z) n z) ≤ (((1 + Z.b₁ + Z.b₂) * (1 + Z.δ) * (B * B) : ℕ) : ℚ) := by
  have hn' : (0 : ℚ) < n * n := by positivity
  refine le_of_mul_le_mul_left ?_ hn'
  rw [← nr_nat_smul, nat_smul_dv hn]
  refine (nr_le (C := (1 + Z.δ) * ((B * n) * (B * n))) fun i ↦ norm_le_of_abs ?_ ?_).trans
    (le_of_eq (by push_cast; ring))
  · have := (h i).1
    change |((z i).re : ℚ)| ≤ _
    exact_mod_cast this
  · have := (h i).2
    change |((z i).im : ℚ)| ≤ _
    exact_mod_cast this

theorem inL_dv {g : Z.Gloc Z.p} {k : ℕ} {z : ZV Z.δ} (hz : z ∈ moved g k) :
    InL g (dv (Z.p.prime ^ k) z) := by
  have hn : Z.p.prime ^ k ≠ 0 := pow_ne_zero _ (prime_prime _).ne_zero
  have e : ∀ v, ((Z.p.prime ^ k : ℕ) : Z.Kloc v) • mv (Z.loc v) (dv (Z.p.prime ^ k) z) =
      mv cl z := fun v ↦ by rw [← map_natCast (Z.loc v), ← mv_smul, nat_smul_dv hn, mv_loc_cz]
  refine ⟨fun w hw i ↦ ?_, ?_⟩
  · have := vd_cl (v := w) z i
    rw [← e w] at this
    exact (qdp_unit_mul (by rw [Nat.cast_pow, map_pow, valued_other hw, one_pow])).1 this
  · have h2 : VD k (mat g⁻¹ *ᵥ mv cl z) := hz
    rw [← e Z.p, Matrix.mulVec_smul, ← add_zero (k : ℤ)] at h2
    exact vd_pow_mul.1 h2

theorem exists_side (c : ℕ) : ∃ B : ℕ, (2 * (c * (B * B)) + 1) ^ 2 < B ^ 6 := by
  refine ⟨2 * c + 2, ?_⟩
  generalize hB : 2 * c + 2 = B
  have h1 : 2 * (c * (B * B)) + 1 < B * (B * B) := by
    have : 1 < B * B := by nlinarith
    nlinarith
  calc _ < (B * (B * B)) ^ 2 := Nat.pow_lt_pow_left h1 two_ne_zero
    _ = B ^ 6 := by ring

variable (Z) in
/-- Every moved lattice contains two short independent vectors. -/
theorem exists_pair : ∃ C : ℕ, ∀ g : Z.Gloc Z.p, ∃ u w : Vec Z, InL g u ∧ InL g w ∧
    nr u ≤ C ∧ nr w ≤ C ∧ 0 < gq u w := by
  classical
  obtain ⟨B, hB⟩ := exists_side ((1 + Z.b₁ + Z.b₂) * (1 + Z.δ))
  refine ⟨(1 + Z.b₁ + Z.b₂) * (1 + Z.δ) * (B * B), fun g ↦ ?_⟩
  obtain ⟨k, hk, hk'⟩ := exists_ldp2 g
  obtain ⟨hI, hle⟩ := moved_index hk hk'
  have hn : 0 < Z.p.prime ^ k := pow_pos (prime_prime _).pos _
  obtain ⟨S, hS, hS'⟩ := exists_fiber hn hB _ hI hle
  obtain ⟨b, hb⟩ : S.Nonempty := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hS)
  have hmem : ∀ u ∈ S.image fun a ↦ dv (Z := Z) (Z.p.prime ^ k) (a - b),
      InL g u ∧ nr u ≤ (((1 + Z.b₁ + Z.b₂) * (1 + Z.δ) * (B * B) : ℕ) : ℚ) := fun u hu ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
    exact ⟨inL_dv (hS' a ha b hb).1, nr_dv_le hn.ne' (hS' a ha b hb).2⟩
  obtain ⟨u, hu, w, hw, h⟩ := exists_indep _ (by
    rwa [card_image_of_injective _ fun a a' e ↦ sub_left_injective (dv_inj hn.ne' e)])
    (fun u hu ↦ (hmem u hu).2) fun u hu w hw ↦ (hmem u hu).1.isZ (hmem w hw).1
  exact ⟨u, w, (hmem u hu).1, (hmem w hw).1, (hmem u hu).2, (hmem w hw).2, h⟩

/-! ### Classes -/

/-- A finite labelling of the elements integral outside `p`, modulo `M`. -/
theorem exists_cls {M : ℕ} (hM : M ≠ 0) : ∃ (α : Type) (_ : Finite α) (f : Z.K → α),
    ∀ x y, (∀ w, w ≠ Z.p → QDp 0 (Z.loc w x)) → (∀ w, w ≠ Z.p → QDp 0 (Z.loc w y)) →
      f x = f y → ∀ w, w ≠ Z.p → QDp (M.factorization w.prime) (Z.loc w x - Z.loc w y) := by
  classical
  let T := (finite_dvd hM).toFinset
  have : ∀ v : Place, NeZero (v.prime ^ M.factorization v.prime) :=
    fun v ↦ ⟨pow_ne_zero _ (prime_prime v).ne_zero⟩
  choose f hf using fun v : Place ↦ exists_label (v := v) (M.factorization v.prime)
  refine ⟨∀ v : T, ZMod (v.1.prime ^ M.factorization v.1.prime) ×
    ZMod (v.1.prime ^ M.factorization v.1.prime), inferInstance,
    fun x v ↦ (f v (Z.loc v x).re, f v (Z.loc v x).im), fun x y hx hy e w hw ↦ ?_⟩
  by_cases hv : w.prime ∣ M
  · have := congrFun e ⟨w, (Set.Finite.mem_toFinset _).2 hv⟩
    simp only [Prod.mk.injEq] at this
    exact ⟨hf w _ _ (hx w hw).1 (hy w hw).1 this.1, hf w _ _ (hx w hw).2 (hy w hw).2 this.2⟩
  · rw [Nat.factorization_eq_zero_of_not_dvd hv]; exact (hx w hw).sub (hy w hw)

end

end ShellLib
