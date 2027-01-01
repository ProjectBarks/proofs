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

public import TernaryKernel.Decay.Main

/-! # Bounded sets and congruence subgroups in `SL₃` over a `p`-adic field -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Sh

open ShellLib.Dc ShellLib.Dc.Loc Matrix Finset Filter Topology
open scoped RealInnerProductSpace

noncomputable section

variable {F : Type*} [Field F] (K : Loc F)

/-- Every entry of `A` lies in `p^{-i} O`. -/
def MB (i : ℤ) (A : M3 F) : Prop := ∀ a b, A a b ∈ K.ball i

/-- Every entry of `v` lies in `p^{-i} O`. -/
def VB (i : ℤ) (v : Fin 3 → F) : Prop := ∀ a, v a ∈ K.ball i

variable {K}

theorem mul_ball {i j : ℤ} {x y : F} (hx : x ∈ K.ball i) (hy : y ∈ K.ball j) :
    x * y ∈ K.ball (i + j) := by
  rw [mem_ball, pw_add, mul_mul_mul_comm]; exact mul_mem hx hy

theorem exists_ball_all {α : Type*} [Finite α] (f : α → F) : ∃ k : ℕ, ∀ a, f a ∈ K.ball k := by
  choose k hk using fun a ↦ exists_ball (K := K) (f a)
  obtain ⟨n, hn⟩ := Finite.exists_le k
  exact ⟨n, fun a ↦ ball_mono (by exact_mod_cast hn a) (hk a)⟩

theorem exists_MB (A : M3 F) : ∃ k : ℕ, MB K k A := by
  obtain ⟨k, hk⟩ := exists_ball_all (K := K) fun p : Fin 3 × Fin 3 ↦ A p.1 p.2
  exact ⟨k, fun a b ↦ hk (a, b)⟩

theorem MB.mono {i j : ℤ} {A : M3 F} (h : MB K i A) (hij : i ≤ j) : MB K j A :=
  fun a b ↦ ball_mono hij (h a b)

theorem VB.mono {i j : ℤ} {v : Fin 3 → F} (h : VB K i v) (hij : i ≤ j) : VB K j v :=
  fun a ↦ ball_mono hij (h a)

theorem MB.mul {i j : ℤ} {A B : M3 F} (hA : MB K i A) (hB : MB K j B) : MB K (i + j) (A * B) :=
  fun a b ↦ by rw [Matrix.mul_apply]; exact sum_mem fun c _ ↦ mul_ball (hA a c) (hB c b)

theorem MB.add {i : ℤ} {A B : M3 F} (hA : MB K i A) (hB : MB K i B) : MB K i (A + B) :=
  fun a b ↦ add_mem (hA a b) (hB a b)

theorem MB.sub {i : ℤ} {A B : M3 F} (hA : MB K i A) (hB : MB K i B) : MB K i (A - B) :=
  fun a b ↦ sub_mem (hA a b) (hB a b)

theorem MB.neg {i : ℤ} {A : M3 F} (hA : MB K i A) : MB K i (-A) :=
  fun a b ↦ neg_mem (hA a b)

theorem MB.tr {i : ℤ} {A : M3 F} (hA : MB K i A) : MB K i Aᵀ := fun a b ↦ hA b a

theorem MB.mulVec {i j : ℤ} {A : M3 F} {v : Fin 3 → F} (hA : MB K i A) (hv : VB K j v) :
    VB K (i + j) (A *ᵥ v) := fun a ↦ show ∑ c, A a c * v c ∈ _ from sum_mem fun c _ ↦ mul_ball (hA a c) (hv c)

theorem MB.vecMul {i j : ℤ} {A : M3 F} {v : Fin 3 → F} (hA : MB K i A) (hv : VB K j v) :
    VB K (j + i) (v ᵥ* A) := fun a ↦ show ∑ c, v c * A c a ∈ _ from sum_mem fun c _ ↦ mul_ball (hv c) (hA c a)

theorem VB.dot {i j : ℤ} {v w : Fin 3 → F} (hv : VB K i v) (hw : VB K j w) :
    v ⬝ᵥ w ∈ K.ball (i + j) := sum_mem fun c _ ↦ mul_ball (hv c) (hw c)

theorem mb_one : MB K 0 1 := fun a b ↦ by
  rw [Matrix.one_apply]; split_ifs
  exacts [mem_ball_zero.2 (one_mem _), zero_mem _]

theorem mb_zero {A : M3 F} : MB K 0 A ↔ ∀ a b, A a b ∈ K.O := by simp [MB, mem_ball_zero]

theorem vb_zero {v : Fin 3 → F} : VB K 0 v ↔ ∀ a, v a ∈ K.O := by simp [VB, mem_ball_zero]

theorem MB.cast {i j : ℤ} {A : M3 F} (h : MB K i A) (e : i = j) : MB K j A := e ▸ h
theorem VB.cast {i j : ℤ} {v : Fin 3 → F} (h : VB K i v) (e : i = j) : VB K j v := e ▸ h

/-- The inverse of an element of `SL₃` with entries in `p^{-k} O` has entries in `p^{-2k} O`. -/
theorem MB.inv {k : ℤ} {g : SL3 F} (h : MB K k (mat g)) : MB K (k + k) (mat g⁻¹) := by
  have e : mat g⁻¹ = adjugate (mat g) := rfl
  rw [e, adjugate_fin_three]
  have p := fun a b c d ↦ mul_ball (h a b) (h c d)
  intro a b
  fin_cases a <;> fin_cases b <;> simp <;> first | apply sub_mem | apply add_mem
  all_goals ((try apply neg_mem); exact p _ _ _ _)

/-- `g` and `g⁻¹` have entries in `p^{-k} O`. -/
def Bd (K : Loc F) (k : ℕ) (g : SL3 F) : Prop := MB K k (mat g) ∧ MB K k (mat g⁻¹)

theorem Bd.mono {k l : ℕ} {g : SL3 F} (h : Bd K k g) (hkl : k ≤ l) : Bd K l g :=
  ⟨h.1.mono (by exact_mod_cast hkl), h.2.mono (by exact_mod_cast hkl)⟩

theorem Bd.inv {k : ℕ} {g : SL3 F} (h : Bd K k g) : Bd K k g⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem Bd.mul {k l : ℕ} {g h : SL3 F} (hg : Bd K k g) (hh : Bd K l h) : Bd K (k + l) (g * h) := by
  refine ⟨(hg.1.mul hh.1).cast (by push_cast; rfl), ?_⟩
  rw [_root_.mul_inv_rev]; exact (hh.2.mul hg.2).cast (by push_cast; ring)

theorem bd_one : Bd K 0 1 := ⟨mb_one, by rw [inv_one]; exact mb_one⟩

theorem exists_bd (g : SL3 F) : ∃ k, Bd K k g := by
  obtain ⟨k, hk⟩ := exists_MB (K := K) (mat g)
  obtain ⟨l, hl⟩ := exists_MB (K := K) (mat g⁻¹)
  exact ⟨k + l, hk.mono (by omega), hl.mono (by omega)⟩

theorem exists_bd_all {α : Type*} [Finite α] (f : α → SL3 F) : ∃ k, ∀ a, Bd K k (f a) := by
  choose k hk using fun a ↦ exists_bd (K := K) (f a)
  obtain ⟨n, hn⟩ := Finite.exists_le k
  exact ⟨n, fun a ↦ (hk a).mono (hn a)⟩

theorem bd_of_MB {k : ℕ} {g : SL3 F} (h : MB K k (mat g)) : Bd K (k + k) g :=
  ⟨h.mono (by omega), h.inv.cast (by push_cast; rfl)⟩

theorem bd_zero_of {g : SL3 F} (h : MB K 0 (mat g)) : Bd K 0 g := ⟨h, h.inv⟩

/-! ### Congruence subgroups -/

theorem mb_sub_one_mul {i : ℤ} (hi : i ≤ 0) {A B : M3 F} (hA : MB K i (A - 1))
    (hB : MB K i (B - 1)) : MB K i (A * B - 1) := by
  rw [show A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) by noncomm_ring]
  exact (((hA.mul hB).mono (by omega)).add hA).add hB

theorem mb_sub_one_inv {i : ℤ} (hi : i ≤ 0) {g : SL3 F} (h : MB K i (mat g - 1)) :
    MB K i (mat g⁻¹ - 1) := by
  have h0 : MB K 0 (mat g) := by simpa using (h.mono hi).add mb_one
  rw [show mat g⁻¹ - 1 = -(mat g⁻¹ * (mat g - 1)) by rw [mul_sub, mat_inv_mul]; simp]
  exact ((h0.inv.mul h).cast (by ring)).neg

variable (K) in
/-- The principal congruence subgroup of level `p^n`. -/
def cong (n : ℕ) : Subgroup (SL3 F) where
  carrier := {g | MB K (-n) (mat g - 1)}
  one_mem' := fun a b ↦ by simp
  mul_mem' ha hb := mb_sub_one_mul (by omega) ha hb
  inv_mem' h := mb_sub_one_inv (by omega) h

theorem mem_cong {n : ℕ} {g : SL3 F} : g ∈ cong K n ↔ MB K (-n) (mat g - 1) := Iff.rfl

theorem cong_anti {m n : ℕ} (h : m ≤ n) : cong K n ≤ cong K m := fun _ hg ↦
  MB.mono hg (by omega)

theorem mem_cong_zero {g : SL3 F} : g ∈ cong K 0 ↔ MB K 0 (mat g) := by
  rw [mem_cong]
  simp only [Nat.cast_zero, neg_zero]
  exact ⟨fun h ↦ by simpa using h.add mb_one, fun h ↦ h.sub mb_one⟩

theorem tv_mem_cong {n : ℕ} {i j : Fin 3} (h : i ≠ j) {c : F} (hc : c ∈ K.ball (-n)) :
    tv h c ∈ cong K n := fun a b ↦ by
  rw [mat_tv, add_sub_cancel_left, single_apply]
  split_ifs
  exacts [hc, zero_mem _]

theorem conj_mem_cong {n k : ℕ} {g u : SL3 F} (hg : Bd K k g) (hu : u ∈ cong K (n + k + k)) :
    g * u * g⁻¹ ∈ cong K n := by
  rw [mem_cong, mat_mul, mat_mul, show mat g * mat u * mat g⁻¹ - 1 =
    mat g * (mat u - 1) * mat g⁻¹ by rw [mul_sub, sub_mul, mul_one, mat_mul_inv]]
  exact ((hg.1.mul hu).mul hg.2).cast (by push_cast; ring)

/-- `x` is fixed by some congruence subgroup. -/
def Smooth {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Dc.Rep G E) (U : ℕ → Subgroup G) (x : E) : Prop := ∃ n, ∀ u ∈ U n, ρ.act u x = x

section Decay
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Dc.Rep (SL3 F) E}

theorem smoothRep_of (h : ∀ x, Smooth ρ (cong K) x) : SmoothRep K ρ := fun x ↦
  let ⟨n, hn⟩ := h x
  ⟨-n, fun _ _ hij _ ht ↦ hn _ (tv_mem_cong hij ht)⟩

/-- Vectors almost fixed by a precompact set are small. -/
def GapOn (ρ : Dc.Rep (SL3 F) E) (K : Loc F) : Prop :=
  ∃ (S : Set (SL3 F)) (C : ℝ), (∀ n, ∃ T : Finset (SL3 F), ∀ g ∈ S, ∃ t ∈ T, t⁻¹ * g ∈ cong K n) ∧
    ∀ (y : E) (ε : ℝ), 0 ≤ ε → (∀ g ∈ S, ρ.dn g y ≤ ε) → ‖y‖ ≤ C * ε

theorem noAtomOn (hs : ∀ x, Smooth ρ (cong K) x) (hG : GapOn ρ K) (x : E) :
    Shears.NoAtom (smoothRep_of hs).smooth x := fun ε hε ↦ by
  have hρ := smoothRep_of hs
  obtain ⟨S, C, hS, hC⟩ := hG
  set r := ε / (|C| + 1) with hrdef
  have hr : 0 < r := by positivity
  obtain ⟨m, hm⟩ := ea_cauchy hρ x (ε := r / 8) (by positivity)
  obtain ⟨l, hl⟩ := hs (ea hρ x m)
  obtain ⟨T, hT⟩ := hS l
  have hz : ∀ g ∈ T, ∀ᶠ n in atTop, ρ.dn g (ea hρ x n) ≤ r / 2 := fun g _ ↦ by
    have h0 : limDn hρ x g = 0 := nu_eq_zero (smallNu_limDn hρ x) (limDn_col hρ x) g
    have h1 : Tendsto (fun n ↦ ρ.dn g (ea hρ x n)) atTop (𝓝 (limDn hρ x g)) := tendsto_lim hρ x g
    rw [h0] at h1
    exact h1.eventually (ge_mem_nhds (by positivity))
  obtain ⟨n, hn, hmn⟩ := (((eventually_all_finset T).2 hz).and (eventually_ge_atTop m)).exists
  refine ⟨n, (hC (ea hρ x n) _ hr.le fun g hg ↦ ?_).trans ?_⟩
  · obtain ⟨t, ht, hu⟩ := hT g hg
    have h1 := ρ.dn_mul_le t (t⁻¹ * g) (ea hρ x n)
    rw [mul_inv_cancel_left] at h1
    have h2 := ρ.dn_le (t⁻¹ * g) (ea hρ x n) (ea hρ x m)
    have e : ρ.dn (t⁻¹ * g) (ea hρ x m) = 0 := by simp [Dc.Rep.dn, hl _ hu]
    linarith [hm n hmn, hn t ht]
  · rw [hrdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self C]

theorem decayOn (hs : ∀ x, Smooth ρ (cong K) x) (hG : GapOn ρ K) (J : ℕ) (x y : E)
    (hx : ∀ u ∈ cong K 0, ρ.act u x = x) (hy : ∀ u ∈ cong K 0, ρ.act u y = y) :
    |⟪ρ.act (dil K J) x, y⟫| ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / √((K.p : ℝ) ^ J) := by
  have hρ := smoothRep_of hs
  have htv : ∀ z, (∀ u ∈ cong K 0, ρ.act u z = z) → ∀ (a b : Fin 3) (h : a ≠ b),
      ∀ t ∈ K.O, ρ.act (tv h t) z = z := fun z hz a b h t ht ↦
    hz _ (tv_mem_cong h (by simpa using mem_ball_zero.2 ht))
  have hb : ∀ z, (∀ u ∈ cong K 0, ρ.act u z = z) → (Shears.avg hρ.smooth).Fix (K.box 0 0) z :=
    fun z hz w hw ↦ by
      change ρ.act (col w) z = z
      rw [col_eq_tv, ρ.act_mul, htv z hz _ _ _ _ (mem_ball_zero.1 hw.2),
        htv z hz _ _ _ _ (mem_ball_zero.1 hw.1)]
  exact Shears.abs_inner_le hρ.smooth 0 J x y (hb x hx) (hb y hy)
    (fun s _ ↦ htv x hx 0 2 (by decide) _ (natCast_mem _ _))
    (fun s _ ↦ htv y hy 2 0 (by decide) _ (natCast_mem _ _))
    (noAtomOn hs hG y)

end Decay

end

end ShellLib.Sh
