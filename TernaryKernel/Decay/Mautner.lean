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

public import TernaryKernel.Decay.Loc
public import TernaryKernel.Decay.SL3

/-! # The Mautner phenomenon for `SL₃` over a `p`-adic field -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Dc

open Matrix.SpecialLinearGroup Loc

variable {F : Type*} [Field F] {K : Loc F} {ν : GroupSeminorm (SL3 F)}

theorem nu_sandwich {G : Type*} [Group G] {ν : GroupSeminorm G} {u v : G} (a : ν u = 0)
    (b : ν v = 0) (g : G) : ν (u * g * v) = ν g := by
  have k : ∀ {u v : G}, ν u = 0 → ν v = 0 → ∀ g, ν (u * g * v) ≤ ν g := fun {u v} a b g ↦ by
    linarith [map_mul_le_add ν (u * g) v, map_mul_le_add ν u g]
  exact (k a b g).antisymm (by
    simpa [mul_assoc] using k (u := u⁻¹) (v := v⁻¹) (by simpa) (by simpa) (u * g * v))

theorem diag2n_apply {i j : Fin 3} (h : i ≠ j) {c : F} (hc : c ≠ 0) (a b : Fin 3) :
    mat (diag2n h c hc) a b =
      if a = b then (if a = i then c else if a = j then c⁻¹ else 1) else 0 := by
  simp [diag2n_coe, Matrix.diagonal_apply]

theorem diag2n_factor {i j : Fin 3} (h : i ≠ j) {c e : F} (hc : c ≠ 0) (he : e ≠ 0) :
    diag2n h c hc =
      tv h ((c - 1) / e) * tv h.symm e * tv h ((c⁻¹ - 1) / e) * tv h.symm (-(c * e)) := by
  apply sl_ext
  ext a b
  rw [diag2n_apply]
  simp only [mat_mul, mul_tv_apply, tv_mul_apply, tv_apply]
  have h' := h.symm
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all <;> field_simp <;> ring

theorem exists_pw_mem (K : Loc F) (x : F) (i : ℤ) : ∃ k : ℕ, K.pw k * x ∈ K.ball i := by
  obtain ⟨k, hk⟩ := exists_ball (K := K) x
  refine ⟨((k : ℤ) - i).toNat, pw_mul_mem_ball.2 (ball_mono ?_ hk)⟩
  omega

/-- `ν` is small on small transvections. -/
def SmallNu (K : Loc F) (ν : GroupSeminorm (SL3 F)) : Prop :=
  ∀ ε > 0, ∃ i : ℤ, ∀ (a b : Fin 3) (h : a ≠ b), ∀ t ∈ K.ball i, ν (tv h t) ≤ ε

variable (cont : SmallNu K ν)
include cont

theorem nu_diag {i j : Fin 3} (h : i ≠ j) (z : ∀ t, ν (tv h t) = 0) {c : F} (hc : c ≠ 0) :
    ν (diag2n h c hc) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (apply_nonneg ..)
  obtain ⟨m, hm⟩ := cont (ε / 2) (by positivity)
  obtain ⟨k, hk⟩ := exists_pw_mem K c m
  obtain ⟨l, hl⟩ := exists_pw_mem K (1 : F) m
  have e1 : K.pw (k + l : ℕ) ∈ K.ball m := by
    have := mul_mem_ball (K.pw_mem k) hl
    rwa [mul_one, ← pw_add, ← Nat.cast_add] at this
  have e2 : c * K.pw (k + l : ℕ) ∈ K.ball m := by
    have := mul_mem_ball (K.pw_mem l) hk
    rwa [← mul_assoc, ← pw_add, ← Nat.cast_add, add_comm l, mul_comm] at this
  rw [diag2n_factor h hc (K.pw_ne (k + l : ℕ)), zero_add]
  refine (map_mul_le_add ..).trans ?_
  rw [nu_sandwich (z _) (z _)]
  linarith [hm _ _ h.symm _ e1, hm _ _ h.symm _ (neg_mem e2)]

theorem nu_root_aux {i j : Fin 3} (h : i ≠ j) {m : ℕ} (hm : 0 < m)
    (k : ∀ t, ν (tv h (K.pw m * t)) = ν (tv h t)) (t : F) : ν (tv h t) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (apply_nonneg ..)
  obtain ⟨r, hr⟩ := cont ε hε
  obtain ⟨n, hn⟩ := exists_pw_mem K t r
  have it : ∀ n : ℕ, ν (tv h (K.pw (m * n : ℕ) * t)) = ν (tv h t) := fun n ↦ by
    induction n with
    | zero => simp [pw_zero]
    | succ n ih => rw [Nat.mul_succ, add_comm, Nat.cast_add, pw_add, mul_assoc, k, ih]
  rw [zero_add, ← it n]
  refine hr _ _ h _ (pw_mul_mem_ball.2 (ball_mono ?_ (pw_mul_mem_ball.1 hn)))
  have : (n : ℤ) ≤ (m * n : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left n hm
  omega

theorem nu_root {i j : Fin 3} (h : i ≠ j) {e : Fin 3 → ℤ} {g : SL3 F}
    (hg : mat g = Matrix.diagonal fun a ↦ K.pw (e a)) (z : ν g = 0) (n : e i ≠ e j) (t : F) :
    ν (tv h t) = 0 := by
  have k : ∀ t, ν (tv h (K.pw (e i) * t)) = ν (tv h (K.pw (e j) * t)) := fun t ↦ by
    rw [← nu_sandwich z (v := g⁻¹) (by simpa) (tv h (K.pw (e j) * t))]
    refine congrArg ν (eq_mul_inv_of_mul_eq (sl_ext ?_))
    ext a b
    rw [mat_mul, mat_mul, hg, Matrix.mul_diagonal, Matrix.diagonal_mul, tv_apply, tv_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hi : i = a
      · subst hi; simp [h.symm]
      · simp [hi]
    · simp only [hab, ite_false]; split_ifs with h2
      · obtain ⟨rfl, rfl⟩ := h2; ring
      · simp
  generalize e i = a, e j = b at n k
  wlog lt : b < a generalizing a b
  · exact this b a n.symm (fun t ↦ (k t).symm) ((not_lt.1 lt).lt_of_ne n)
  obtain ⟨m, rfl⟩ := Int.le.dest lt.le
  refine nu_root_aux cont h (m := m) (by omega) (fun t ↦ ?_) t
  have := k ((K.pw b)⁻¹ * t)
  rwa [mul_inv_cancel_left₀ (K.pw_ne b), pw_add, mul_comm (K.pw b), mul_assoc,
    mul_inv_cancel_left₀ (K.pw_ne b)] at this

/-- **Mautner phenomenon.** A seminorm on `SL₃(F)` that is small on small transvections and
vanishes on the root group `(0, 1)` vanishes. -/
theorem nu_eq_zero (z : ∀ t, ν (tv (i := 0) (j := 1) zero_ne_one t) = 0) (g : SL3 F) :
    ν g = 0 := by
  have hc : K.pw 1 ≠ 0 := K.pw_ne 1
  have hg : mat (diag2n (zero_ne_one : (0 : Fin 3) ≠ 1) _ hc) =
      Matrix.diagonal fun a ↦ K.pw (![1, -1, 0] a) := by
    change Matrix.diagonal _ = _
    congr 1; ext a; fin_cases a <;> simp [pw_neg, pw_zero]
  have r (i j : Fin 3) (h : i ≠ j) := nu_root cont h hg (nu_diag cont zero_ne_one z hc) <| by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  exact diagonal_transvection_induction' (ν · = 0) g (fun i j h _ ↦ nu_diag cont h (r i j h)) r
    fun u v a b ↦ by simpa using nu_sandwich a b 1

end ShellLib.Dc
