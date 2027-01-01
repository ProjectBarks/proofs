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

public import TernaryKernel.Decay.Avg

/-! # Decay of matrix coefficients from averages over a grid of subgroups -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Dc

open scoped RealInnerProductSpace
open Finset

noncomputable section

variable {V E : Type*} [AddCommGroup V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted AM-GM bound for an inner product. -/
theorem inner_le_amgm (x y : E) {l : ℝ} (hl : 0 < l) :
    ⟪x, y⟫ ≤ (l * ‖x‖ ^ 2 + ‖y‖ ^ 2 / l) / 2 := by
  have h := sq_nonneg ‖l • x - y‖
  rw [norm_sub_sq_real, norm_smul, inner_smul_left, mul_pow, Real.norm_of_nonneg hl.le] at h
  simp only [conj_trivial] at h
  rw [show (l * ‖x‖ ^ 2 + ‖y‖ ^ 2 / l) / 2 = (l ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * l) by
    field_simp, le_div_iff₀ (by positivity)]
  linarith

/-- Bessel's inequality for orthogonal components of `y`. -/
theorem bessel {ι : Type*} (s : Finset ι) (v : ι → E) (y : E)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ = 0) (hy : ∀ i ∈ s, ⟪v i, y⟫ = ‖v i‖ ^ 2) :
    ∑ i ∈ s, ‖v i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h1 : ⟪∑ i ∈ s, v i, y⟫ = ∑ i ∈ s, ‖v i‖ ^ 2 := by rw [sum_inner]; exact sum_congr rfl hy
  have h2 : ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, sum_eq_single_of_mem i hi fun j hj hne ↦ ho i hi j hj hne.symm,
      real_inner_self_eq_norm_sq]
  have h := sq_nonneg ‖(∑ i ∈ s, v i) - y‖
  rw [norm_sub_sq_real, h1, h2] at h
  linarith

namespace Avg

variable {A : Avg V E}

/-- `f` intertwines the action with `φ`. -/
def Inter (A : Avg V E) (f : E →ₗ[ℝ] E) (φ : V →+ V) : Prop :=
  ∀ t x, f (A.act t x) = A.act (φ t) (f x)

theorem Inter.pr {f : E →ₗ[ℝ] E} {φ : V →+ V} (h : A.Inter f φ) {L : AddSubgroup V}
    (hL : A.Ok L) (x : E) : f (A.pr L x) = A.pr (L.map φ) (f x) :=
  map_pr hL f (fun x hx ↦ by rintro _ ⟨t, ht, rfl⟩; rw [← h, hx t ht])
    (fun t ht ↦ ⟨φ t, AddSubgroup.mem_map_of_mem φ ht, h t⟩) x

theorem Inter.pr' {f : E →ₗ[ℝ] E} {φ : V →+ V} (h : A.Inter f φ) {L M : AddSubgroup V}
    (hL : A.Ok L) (e : L.map φ = M) (x : E) : f (A.pr L x) = A.pr M (f x) := e ▸ h.pr hL x

theorem pr_pr_eq {L M N : AddSubgroup V} (hL : A.Ok L) (hM : A.Ok M) (e : L ⊔ M = N) (x : E) :
    A.pr L (A.pr M x) = A.pr N x := e ▸ pr_pr hL hM x

theorem pr_mem_aug {L M : AddSubgroup V} (hL : A.Ok L) {x : E} (hx : x ∈ A.aug M) :
    A.pr L x ∈ A.aug M := by
  refine map_aug (A.pr L) (pr_of_fix fun _ _ ↦ map_zero _) (fun a b ↦ ?_) (fun c a ↦ ?_)
    (fun t ht y ↦ ?_) hx
  · refine IsPr.eq ⟨(fix_pr hL a).add (fix_pr hL b), ?_⟩
    rw [add_sub_add_comm]; exact add_mem (isPr hL a).2 (isPr hL b).2
  · refine IsPr.eq ⟨fun t ht ↦ by rw [map_smul, fix_pr hL a t ht], ?_⟩
    rw [← smul_sub]; exact Submodule.smul_mem _ c (isPr hL a).2
  · have : A.Inter (A.act t) (AddMonoidHom.id V) := fun s x ↦ A.act_comm t s x
    rw [pr_sub hL, ← this.pr' hL (AddSubgroup.map_id L)]
    exact sub_mem_aug ht _

/-- Orthogonality criterion. -/
theorem inner_eq_zero_of {L M N : AddSubgroup V} (hL : A.Ok L) (hM : A.Ok M) (hN : N ≤ L ⊔ M)
    {a b : E} (ha : A.Fix L a) (hb : A.Fix M b) (hb' : b ∈ A.aug N) : ⟪a, b⟫ = 0 := by
  rw [← inner_pr_right hL ha, ← pr_of_fix hb, pr_pr hL hM, pr_eq_zero (aug_mono hN hb'),
    inner_zero_right]

/-- The component of `x` fixed by `L` and orthogonal to the vectors fixed by `M`. -/
def cmp (A : Avg V E) (L M : AddSubgroup V) (x : E) : E := A.pr L x - A.pr M x

section cmp
variable {L M : AddSubgroup V} (hL : A.Ok L) (hM : A.Ok M) (h : L ≤ M)
include hL hM h

theorem fix_cmp (x : E) : A.Fix L (A.cmp L M x) := (fix_pr hL x).sub ((fix_pr hM x).mono h)

theorem cmp_mem_aug (x : E) : A.cmp L M x ∈ A.aug M := by
  have := (isPr hM (A.pr L x)).2
  rwa [pr_pr_of_le hL hM h] at this

theorem sq_cmp (x : E) : ‖A.cmp L M x‖ ^ 2 = ‖A.pr L x‖ ^ 2 - ‖A.pr M x‖ ^ 2 := by
  rw [cmp, ← pr_pr_of_le hL hM h x, sq_sub_pr hM]

theorem inner_cmp_left (x y : E) : ⟪A.cmp L M x, y⟫ = ⟪A.cmp L M x, A.cmp L M y⟫ := by
  have h1 : ⟪A.cmp L M x, A.pr M y⟫ = 0 := inner_aug (cmp_mem_aug hL hM h x) (fix_pr hM y)
  rw [show A.cmp L M y = A.pr L y - A.pr M y from rfl, inner_sub_right, h1,
    inner_pr_right hL (fix_cmp hL hM h x)]
  rw [sub_zero]

theorem inner_cmp_self (x : E) : ⟪A.cmp L M x, x⟫ = ‖A.cmp L M x‖ ^ 2 := by
  rw [inner_cmp_left hL hM h, real_inner_self_eq_norm_sq]

theorem inner_pr_split (x y : E) :
    ⟪A.pr L x, A.pr L y⟫ = ⟪A.cmp L M x, A.cmp L M y⟫ + ⟪A.pr M x, A.pr M y⟫ := by
  have h1 : ⟪A.cmp L M x, A.pr M y⟫ = 0 := inner_aug (cmp_mem_aug hL hM h x) (fix_pr hM y)
  have h2 : ⟪A.pr M x, A.cmp L M y⟫ = 0 := by
    rw [real_inner_comm]; exact inner_aug (cmp_mem_aug hL hM h y) (fix_pr hM x)
  have e : ∀ z, A.pr L z = A.cmp L M z + A.pr M z := fun z ↦ by rw [cmp, sub_add_cancel]
  rw [e x, e y, inner_add_left, inner_add_right, inner_add_right, h1, h2]; ring

end cmp

/-- Telescoping over a chain. -/
theorem sum_sq_cmp (C : ℕ → AddSubgroup V) (hC : ∀ n, A.Ok (C n)) (hm : ∀ n, C n ≤ C (n + 1))
    (x : E) (N : ℕ) :
    ∑ n ∈ range N, ‖A.cmp (C n) (C (n + 1)) x‖ ^ 2 = ‖A.pr (C 0) x‖ ^ 2 - ‖A.pr (C N) x‖ ^ 2 := by
  simp_rw [fun n ↦ sq_cmp (hC n) (hC (n + 1)) (hm n) x]
  exact sum_range_sub' (fun n ↦ ‖A.pr (C n) x‖ ^ 2) N

/-! ### One side: sheared components carry little mass -/

/-- A family of shears separating the components between `B n` and `B n ⊔ Q (n+1)`. -/
structure Fan (A : Avg V E) (ι : Type*) where
  Q : ℕ → AddSubgroup V
  B : ℕ → AddSubgroup V
  okQ : ∀ n, A.Ok (Q n)
  okB : ∀ n, A.Ok (B n)
  mono : ∀ n, Q n ≤ Q (n + 1)
  le : ∀ n, Q n ≤ B n
  f : ι → E →ₗ[ℝ] E
  φ : ι → V →+ V
  inter : ∀ s, A.Inter (f s) (φ s)
  iso : ∀ s x y, ⟪f s x, f s y⟫ = ⟪x, y⟫
  okC : ∀ s n, A.Ok ((B n).map (φ s))
  mapQ : ∀ s n, (Q n).map (φ s) = Q n
  sep : ∀ s t n, s ≠ t → Q (n + 1) ≤ (B n).map (φ s) ⊔ (B n).map (φ t)

namespace Fan

variable {ι : Type*} [Fintype ι] (F : Fan A ι)

theorem norm_f (s : ι) (x : E) : ‖F.f s x‖ = ‖x‖ := by
  have h := F.iso s x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem level_le (y : E) (hy : ∀ s, F.f s y = y) (n : ℕ) :
    Fintype.card ι * ‖A.cmp (F.B n) (F.B n ⊔ F.Q (n + 1)) y‖ ^ 2 ≤
      ‖A.cmp (F.Q n) (F.Q (n + 1)) y‖ ^ 2 := by
  have hB := F.okB n
  have hQ := F.okQ n
  have hQ' := F.okQ (n + 1)
  have hBQ := A.ok_sup _ _ hB hQ'
  set z := A.cmp (F.B n) (F.B n ⊔ F.Q (n + 1)) y with hz
  have ez : z = A.pr (F.B n) (A.cmp (F.Q n) (F.Q (n + 1)) y) := by
    rw [hz, cmp, cmp, pr_sub hB, pr_pr_eq hB hQ (sup_eq_left.2 (F.le n)), pr_pr hB hQ']
  have hza : z ∈ A.aug (F.Q (n + 1)) := ez ▸ pr_mem_aug hB (cmp_mem_aug hQ hQ' (F.mono n) y)
  have hfix : ∀ s, A.Fix ((F.B n).map (F.φ s)) (F.f s z) := by
    rintro s _ ⟨t, ht, rfl⟩
    rw [← F.inter s, fix_cmp hB hBQ le_sup_left y t ht]
  have haug : ∀ s, F.f s z ∈ A.aug (F.Q (n + 1)) := fun s ↦ by
    rw [← F.mapQ s (n + 1)]
    exact map_aug (F.f s) (map_zero _) (map_add _) (map_smul _)
      (fun t ht x ↦ by rw [map_sub, F.inter s]; exact sub_mem_aug (AddSubgroup.mem_map_of_mem _ ht) _) hza
  have hS : ∀ s, F.f s (A.cmp (F.Q n) (F.Q (n + 1)) y) = A.cmp (F.Q n) (F.Q (n + 1)) y :=
    fun s ↦ by
      rw [cmp, map_sub, (F.inter s).pr' hQ (F.mapQ s n), (F.inter s).pr' hQ' (F.mapQ s _), hy]
  have := bessel univ (fun s ↦ F.f s z) (A.cmp (F.Q n) (F.Q (n + 1)) y)
    (fun s _ t _ hst ↦ inner_eq_zero_of (F.okC s n) (F.okC t n) (F.sep s t n hst)
      (hfix s) (hfix t) (haug t))
    (fun s _ ↦ by
      rw [← hS s, F.iso, F.norm_f, ← real_inner_self_eq_norm_sq, ez,
        ← inner_pr_right hB (fix_pr hB _)])
  simpa [F.norm_f] using this

/-- The components of a shear-invariant vector carry at most `1/|ι|` of its mass. -/
theorem sum_le (y : E) (hy : ∀ s, F.f s y = y) (N : ℕ) :
    Fintype.card ι * ∑ n ∈ range N, ‖A.cmp (F.B n) (F.B n ⊔ F.Q (n + 1)) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [mul_sum]
  refine (sum_le_sum fun n _ ↦ F.level_le y hy n).trans ?_
  rw [sum_sq_cmp F.Q F.okQ F.mono]
  nlinarith [sq_pr_le (F.okQ 0) y, sq_nonneg ‖A.pr (F.Q N) y‖]

end Fan

/-! ### The staircase -/

/-- Bound along a staircase `C 0 ≤ D 0 ≤ C 1 ≤ D 1 ≤ …`. -/
theorem stair_le (C D : ℕ → AddSubgroup V) (hC : ∀ n, A.Ok (C n)) (hD : ∀ n, A.Ok (D n))
    (h1 : ∀ n, C n ≤ D n) (h2 : ∀ n, D n ≤ C (n + 1)) (x y : E) {l : ℝ} (hl : 0 < l) (N : ℕ) :
    ⟪A.pr (C 0) x, A.pr (C 0) y⟫ ≤
      (l * ‖A.pr (C 0) x‖ ^ 2 + l * ‖A.pr (C 0) y‖ ^ 2) / 2 +
      ((∑ n ∈ range N, ‖A.cmp (C n) (D n) y‖ ^ 2) +
        ∑ n ∈ range N, ‖A.cmp (D n) (C (n + 1)) x‖ ^ 2) / l / 2 +
      ⟪A.pr (C N) x, A.pr (C N) y⟫ := by
  suffices H : ⟪A.pr (C 0) x, A.pr (C 0) y⟫ ≤
      (l * (‖A.pr (C 0) x‖ ^ 2 - ‖A.pr (C N) x‖ ^ 2) +
        l * (‖A.pr (C 0) y‖ ^ 2 - ‖A.pr (C N) y‖ ^ 2)) / 2 +
      ((∑ n ∈ range N, ‖A.cmp (C n) (D n) y‖ ^ 2) +
        ∑ n ∈ range N, ‖A.cmp (D n) (C (n + 1)) x‖ ^ 2) / l / 2 +
      ⟪A.pr (C N) x, A.pr (C N) y⟫ by
    nlinarith [mul_nonneg hl.le (sq_nonneg ‖A.pr (C N) x‖),
      mul_nonneg hl.le (sq_nonneg ‖A.pr (C N) y‖)]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have e1 := inner_pr_split (hC n) (hD n) (h1 n) x y
    have e2 := inner_pr_split (hD n) (hC (n + 1)) (h2 n) x y
    have a1 := inner_le_amgm (A.cmp (C n) (D n) x) (A.cmp (C n) (D n) y) hl
    have a2 := inner_le_amgm (A.cmp (D n) (C (n + 1)) y) (A.cmp (D n) (C (n + 1)) x) hl
    rw [real_inner_comm (A.cmp (D n) (C (n + 1)) x)] at a2
    have b1 := sq_cmp (hC n) (hD n) (h1 n) x
    have b2 := sq_cmp (hD n) (hC (n + 1)) (h2 n) x
    have b3 := sq_cmp (hC n) (hD n) (h1 n) y
    have b4 := sq_cmp (hD n) (hC (n + 1)) (h2 n) y
    have c1 := mul_nonneg hl.le (sq_nonneg ‖A.cmp (D n) (C (n + 1)) x‖)
    have c2 := mul_nonneg hl.le (sq_nonneg ‖A.cmp (C n) (D n) y‖)
    simp only [add_div]
    simp only [add_div] at ih
    have k1 : l * (‖A.pr (C 0) x‖ ^ 2 - ‖A.pr (C (n + 1)) x‖ ^ 2) =
        l * (‖A.pr (C 0) x‖ ^ 2 - ‖A.pr (C n) x‖ ^ 2) + l * ‖A.cmp (C n) (D n) x‖ ^ 2 +
          l * ‖A.cmp (D n) (C (n + 1)) x‖ ^ 2 := by rw [b1, b2]; ring
    have k2 : l * (‖A.pr (C 0) y‖ ^ 2 - ‖A.pr (C (n + 1)) y‖ ^ 2) =
        l * (‖A.pr (C 0) y‖ ^ 2 - ‖A.pr (C n) y‖ ^ 2) + l * ‖A.cmp (C n) (D n) y‖ ^ 2 +
          l * ‖A.cmp (D n) (C (n + 1)) y‖ ^ 2 := by rw [b3, b4]; ring
    rw [k1, k2]
    linarith

end Avg

end

end ShellLib.Dc
