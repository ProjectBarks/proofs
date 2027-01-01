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

public import FunctionFieldKernel.Approx.Weak

/-!
# The filtration of `SL₁(D)` modulo powers of an integral modulus `M` on a finite set of places
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Approx

open IsDedekindDomain
open KernelCore.Algebra (Q sc coord ofCoord coord_smul coord_ofCoord Bd bd_zero exists_bd nadd_le_of
  nsub_le_of nmul_le emb pi norm_pi_pos norm_pi_lt qinv mul_star_self sc_mul mul_sc sc_smul
  norm_eq_of_sub_lt)

variable {k : Type} [Field k] [FFld k]

/-! ### Powers in a quadratic subalgebra -/

section Pow

variable {F : Type} [CommRing F] {a b : F}

/-- Coordinates of `(c + X) ^ n` when `X² = δ`. -/
def pw (c δ : F) : ℕ → F × F
  | 0 => (1, 0)
  | n + 1 => (c * (pw c δ n).1 + δ * (pw c δ n).2, (pw c δ n).1 + c * (pw c δ n).2)

theorem pow_eq_pw {x : Q F a b} (hx : x.re = 0) (c : F) (n : ℕ) :
    (sc c + x) ^ n = sc (pw c (bil x x) n).1 + (pw c (bil x x) n).2 • x := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    rw [pow_succ', ih, pw]
    generalize pw c (bil x x) n = p
    ext <;> simp [bil, hx] <;> ring

theorem pure_sc_add {x : Q F a b} (hx : x.re = 0) (c : F) : pure (sc c + x) = x := by
  ext <;> simp [hx]

theorem pure_pow (x : Q F a b) (n : ℕ) :
    pure (x ^ n) = (pw x.re (bil (pure x) (pure x)) n).2 • pure x := by
  have := pow_eq_pw (pure_re x) x.re n
  rw [sc_add_pure] at this
  rw [this, pure_sc_add (by simp)]

end Pow

/-! ### The modulus -/

/-- An integral modulus on `V`. -/
structure Mod (V : Finset (Place k)) where
  M : k
  ne : M ≠ 0
  itg : Itg M
  lt : ∀ v ∈ V, ‖emb v M‖ < 1
  two : ∀ v ∈ V, ‖emb v M‖ ≤ ‖(2 : Kv v)‖

def Mod.mk' (V : Finset (Place k)) : Mod V where
  M := ∏ v ∈ V, uf v
  ne := Finset.prod_ne_zero_iff.2 fun v _ => uf_ne v
  itg := Itg.prod V fun v _ => itg_coe _
  lt v hv := by
    classical
    exact (nv_prod_le (fun w _ => itg_coe _) hv v).trans_lt (norm_pi_lt v)
  two v _ := by rw [nv_two]; exact Itg.prod V (fun w _ => itg_coe _) v

namespace Mod

variable {V : Finset (Place k)} (μ : Mod V)

/-- The radius of level `r`. -/
def t (r : ℕ) (v : Place k) : ℝ := ‖(emb v μ.M)‖ ^ r

theorem M_ne : μ.M ≠ 0 := μ.ne
theorem npos (v : Place k) : 0 < ‖emb v μ.M‖ := nv_pos v μ.ne
theorem t_pos (r : ℕ) (v : Place k) : 0 < μ.t r v := pow_pos (μ.npos v) r
theorem t_le_one (r : ℕ) (v : Place k) : μ.t r v ≤ 1 := pow_le_one₀ (norm_nonneg _) (μ.itg v)
theorem t_anti (v : Place k) : Antitone (μ.t · v) := pow_right_anti₀ (norm_nonneg _) (μ.itg v)
theorem t_add (r s : ℕ) (v : Place k) : μ.t (r + s) v = μ.t r v * μ.t s v := pow_add _ _ _
theorem t_zero (v : Place k) : μ.t 0 v = 1 := pow_zero _
theorem nv_pow (r : ℕ) (v : Place k) : nv v ((μ.M : k) ^ r) = μ.t r v := by simp [nv, t]

theorem exists_t_le (f : Place k → ℝ) (hf : ∀ v ∈ V, 0 < f v) :
    ∃ r, ∀ v ∈ V, μ.t r v ≤ f v :=
  exists_common V (fun v r => μ.t r v ≤ f v) (fun v _ _ h h' => (μ.t_anti v h).trans h')
    fun v hv => (exists_pow_lt_of_lt_one (hf v hv) (μ.lt v hv)).imp fun _ h => h.le

/-- A common positive radius below level `r`. -/
theorem exists_le_t (r : ℕ) : ∃ s > 0, ∀ v ∈ V, s ≤ μ.t r v :=
  exists_pos_le V (μ.t r) fun v _ => μ.t_pos r v

/-- `u` is a unit on `V`. -/
def IsU (V : Finset (Place k)) (u : k) : Prop := ∀ v ∈ V, nv v u = 1

end Mod

namespace Ctx

variable {X : Ctx k} {V : Finset (Place k)}

theorem nrd_eq_re (g : X.G) : g.val.re ^ 2 - bil (pure g.val) (pure g.val) = 1 := by
  rw [← g.norm_eq]; simp [nrd, bil]; ring

theorem at_bil {v : Place k} {t : ℝ} {x : X.D} (hx : At v t x) :
    nv v (bil x x) ≤ t * t := by
  have := (At.pure hx).nrd
  rw [nrd_of_re (pure_re x)] at this
  simp only [nv, map_neg, norm_neg] at this; exact this

theorem re_sub_one (g : X.G) : (g.val - 1).re = g.val.re - 1 := by simp

theorem sub_one_eq (g : X.G) : g.val - 1 = sc (g.val.re - 1) + pure g.val := by ext <;> simp

theorem pure_sub_one (g : X.G) : pure (g.val - 1) = pure g.val := by ext <;> simp

/-- The real part of a deep element is as close to `1` as its pure part is to `0`. -/
theorem re_near (μ : Mod V) {v : Place k} (hv : v ∈ V) {g : X.G} {r : ℕ} (hr : 1 ≤ r)
    (h0 : At v (μ.t 2 v) (g.val - 1)) (h : At v (μ.t r v) (pure g.val)) :
    At v (μ.t r v) (g.val - 1) := by
  rw [sub_one_eq]
  refine (at_sc ?_).add h
  have h1 := h0.re
  have h2 : nv v (bil (pure g.val) (pure g.val)) ≤ _ := at_bil h

  rw [re_sub_one] at h1
  have h3 : (g.val.re - 1) * (g.val.re + 1) = bil (pure g.val) (pure g.val) := by
    linear_combination nrd_eq_re g
  rw [← h3] at h2
  simp only [nv, map_sub, map_add, map_mul, map_one, norm_mul] at h1 h2 ⊢
  have hM := μ.npos v
  have hlt : μ.t 2 v < ‖(2 : Kv v)‖ := by
    rw [Mod.t, pow_two]
    exact (mul_lt_of_lt_one_left hM (μ.lt v hv)).trans_le (μ.two v hv)
  have h4 : ‖emb v g.val.re + 1‖ = ‖(2 : Kv v)‖ := norm_eq_of_sub_lt (by
    rw [show emb v g.val.re + 1 - 2 = emb v g.val.re - 1 by ring]; exact h1.trans_lt hlt)
  rw [h4] at h2
  refine le_of_mul_le_mul_right (h2.trans ?_) (hM.trans_le (μ.two v hv))
  refine mul_le_mul_of_nonneg_left ((μ.t_anti v hr).trans ?_) (μ.t_pos r v).le
  simpa [Mod.t] using μ.two v hv

variable (X) in
/-- Elements congruent to `1` modulo `M ^ r` on `V`. -/
def Fv (μ : Mod V) (r : ℕ) : Subgroup X.G where
  carrier := {g | ∀ v ∈ V, X.toLoc v g ∈ cong (X.ia v) (X.ib v) (μ.t r v) (μ.t_pos r v).le}
  one_mem' v _ := by rw [map_one]; exact one_mem _
  mul_mem' ha hb v hv := by rw [map_mul]; exact mul_mem (ha v hv) (hb v hv)
  inv_mem' ha v hv := by rw [map_inv]; exact inv_mem (ha v hv)

theorem mem_F {μ : Mod V} {r : ℕ} {g : X.G} :
    g ∈ X.Fv μ r ↔ ∀ v ∈ V, At v (μ.t r v) (g.val - 1) :=
  ⟨fun h v hv => by unfold At; rw [map_sub, map_one]; exact (h v hv).2,
    fun h v hv => mem_cong_of_le (μ.t_le_one r v) (by
      have := h v hv; unfold At at this; rwa [map_sub, map_one] at this)⟩

variable (X) in
/-- Pure quaternions divisible by `M ^ r` on `V`. -/
def Lv (μ : Mod V) (r : ℕ) : AddSubgroup X.D where
  carrier := {y | y.re = 0 ∧ ∀ v ∈ V, At v (μ.t r v) y}
  zero_mem' := ⟨rfl, fun v _ => at_zero (μ.t_pos r v).le⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], fun v hv => (ha.2 v hv).add (hb.2 v hv)⟩
  neg_mem' ha := ⟨by simp [ha.1], fun v hv => (ha.2 v hv).neg⟩

theorem mem_L {μ : Mod V} {r : ℕ} {y : X.D} :
    y ∈ X.Lv μ r ↔ y.re = 0 ∧ ∀ v ∈ V, At v (μ.t r v) y := Iff.rfl

theorem nsmul_eq (n : ℕ) (y : X.D) : n • y = (n : k) • y := (Nat.cast_smul_eq_nsmul k n y).symm

theorem smul_mem_L_iff (μ : Mod V) (r j : ℕ) (y : X.D) :
    ((μ.M : k) ^ j) • y ∈ X.Lv μ (r + j) ↔ y ∈ X.Lv μ r := by
  have h0 : (μ.M : k) ^ j ≠ 0 := pow_ne_zero _ μ.M_ne
  rw [mem_L, mem_L]
  refine and_congr (by simp [μ.M_ne]) (forall₂_congr fun v _ => ?_)
  rw [μ.t_add, mul_comm, ← μ.nv_pow, at_smul_iff h0]

theorem unit_smul_mem_L_iff (μ : Mod V) (r : ℕ) {u : k} (hu : Mod.IsU V u) (hu0 : u ≠ 0)
    (y : X.D) : u • y ∈ X.Lv μ r ↔ y ∈ X.Lv μ r := by
  rw [mem_L, mem_L]
  refine and_congr (by simp [hu0]) (forall₂_congr fun v hv => ?_)
  have := at_smul_iff (v := v) (t := μ.t r v) (x := y) hu0
  rwa [hu v hv, one_mul] at this

theorem pure_mul_err (x y : X.D) : pure (x * y) - (pure x + pure y) =
    (x.re - 1) • pure y + (y.re - 1) • pure x + pure (pure x * pure y) := by
  ext <;> simp <;> ring

end Ctx

end KernelCore.Approx

end
