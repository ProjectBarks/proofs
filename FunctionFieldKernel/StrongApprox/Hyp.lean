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

public import FunctionFieldKernel.StrongApprox.Torus

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace StrongApproximation

open KernelCore KernelCore.Approx
open KernelCore.Algebra (Q sc Bd emb Splits int_ne_zero norm_int_le)

/-! # A hyperbolic element integral outside one split place -/

variable {k : Type} [Field k] [FFld k] [RatF k]

/-- The image of an integer in `k`. -/
abbrev ik (x : OInt k) : k := algebraMap (OInt k) k x

/-- Two short elements with the same cofactor, congruent modulo it. -/
theorem exists_pair {v : Place k} {δ : OInt k} {z : Kv v} {M : ℕ}
    (t : ∀ m, Short v δ z (M * m)) :
    ∃ m n, m < n ∧ (t m).c = (t n).c ∧ (t m).c ∣ (t n).x - (t m).x ∧
      (t m).c ∣ (t n).y - (t m).y := by
  let C := {c : OInt k // c ≠ 0 ∧ pdeg c ≤ pdeg δ + 2}
  have : Finite C := (finite_pdeg_le (k := k) (pdeg δ + 2)).subset
    (t := {c | c ≠ 0 ∧ pdeg c ≤ pdeg δ + 2}) fun _ h => h.2
  let R := fun c : C => OInt k ⧸ Ideal.span {c.1}
  have : ∀ c : C, Finite (R c) := fun c =>
    Ring.HasFiniteQuotients.finiteQuotient (by simpa using c.2.1)
  let col : ℕ → Σ c : C, R c × R c := fun m =>
    ⟨⟨(t m).c, (t m).c0, (t m).cB⟩, Ideal.Quotient.mk _ (t m).x, Ideal.Quotient.mk _ (t m).y⟩
  obtain ⟨m, n, hmn, h⟩ := exists_lt_eq col
  have key : ∀ (c c' : C) (x y x' y' : OInt k),
      (⟨c, Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ y⟩ : Σ c : C, R c × R c) =
        ⟨c', Ideal.Quotient.mk _ x', Ideal.Quotient.mk _ y'⟩ →
      c.1 = c'.1 ∧ c.1 ∣ x' - x ∧ c.1 ∣ y' - y := by
    intro c c' x y x' y' h
    obtain rfl : c = c' := congrArg Sigma.fst h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
    exact ⟨rfl, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h.1.symm),
      Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h.2.symm)⟩
  exact ⟨m, n, hmn, key _ _ _ _ _ _ h⟩

/-- The quotient of two congruent short elements. -/
theorem exists_quot {v : Place k} {δ : OInt k} {z : Kv v} (hz : z ^ 2 = ep v δ) {i d : ℕ}
    (t₁ : Short v δ z i) (t₂ : Short v δ z (i + d))
    (hd : ‖ep v (pg v)‖ ^ d < ‖ep v t₁.c‖ ^ 2) (hc : t₁.c = t₂.c)
    (hx : t₁.c ∣ t₂.x - t₁.x) (hy : t₁.c ∣ t₂.y - t₁.y) :
    ∃ x y : OInt k, x ^ 2 - δ * y ^ 2 = pg v ^ (2 * (i + (i + d))) ∧
      ‖ep v (pg v)‖ ^ (i + (i + d)) < ‖2 * ep v x‖ := by
  have hn₂ := t₂.nrm
  rw [← hc] at hn₂
  obtain ⟨x, hx'⟩ : t₁.c ∣ t₂.x * t₁.x - δ * t₂.y * t₁.y := by
    rw [show t₂.x * t₁.x - δ * t₂.y * t₁.y = (t₂.x - t₁.x) * t₁.x - δ * (t₂.y - t₁.y) * t₁.y +
      (t₁.x ^ 2 - δ * t₁.y ^ 2) by ring, t₁.nrm]
    exact dvd_add (dvd_sub (hx.mul_right _) ((hy.mul_left _).mul_right _)) (dvd_mul_left _ _)
  obtain ⟨y, hy'⟩ : t₁.c ∣ t₂.y * t₁.x - t₂.x * t₁.y := by
    rw [show t₂.y * t₁.x - t₂.x * t₁.y = (t₂.y - t₁.y) * t₁.x - (t₂.x - t₁.x) * t₁.y by ring]
    exact dvd_sub (hy.mul_right _) (hx.mul_right _)
  refine ⟨x, y, mul_left_cancel₀ (pow_ne_zero 2 t₁.c0) ?_, ?_⟩
  · linear_combination (t₂.x * t₁.x - δ * t₂.y * t₁.y + t₁.c * x) * (-hx') +
      δ * (t₂.y * t₁.x - t₂.x * t₁.y + t₁.c * y) * hy' +
      (t₂.x ^ 2 - δ * t₂.y ^ 2) * t₁.nrm + pg v ^ (2 * i) * t₁.c * hn₂
  · have hκ := ep_pos v t₁.c0
    have h₂ := t₂.prod_eq hz
    rw [← hc] at h₂
    have := trace_est (ep_pos v (pg_ne v)) hκ (norm_int_le v _) hd t₁.small t₂.small
      (t₁.conj_le hz) (t₁.prod_eq hz) h₂
    have e : (ep v t₂.x + ep v t₂.y * z) * (ep v t₁.x - ep v t₁.y * z) +
        (ep v t₂.x - ep v t₂.y * z) * (ep v t₁.x + ep v t₁.y * z) = ep v t₁.c * (2 * ep v x) := by
      have := congrArg (ep v) hx'
      simp only [map_sub, map_mul, ← hz] at this
      linear_combination 2 * this
    rw [e, norm_mul] at this
    exact lt_of_mul_lt_mul_left this hκ.le

namespace Ctx

open KernelCore.Approx.Ctx

variable {X : Ctx k}

/-- An element of norm one, integral outside `v`, with large trace at `v`, not commuting
with `u`. -/
theorem exists_hyp {v : Place k} (hv : Splits (emb v X.a) (emb v X.b)) (u : X.D) :
    ∃ s : X.G, (∀ w, w ≠ v → At w 1 s.val) ∧ 1 < nv v (trd s.val) ∧
      (pure u ≠ 0 → ¬ Commute s.val u) := by
  obtain ⟨e₀, he₀, ⟨z₀, hz₀⟩, hne, hcomm⟩ := exists_split_pure hv u
  obtain ⟨n, hn, -, he⟩ := exists_den_D e₀
  set e : X.D := n • e₀
  have hre : e.re = 0 := by simp [e, he₀]
  obtain ⟨δ, hδ⟩ : ∃ δ : OInt k, ik δ = bil e e := Itg.exists fun w => by
    have := (he w).nrd
    rw [nrd_of_re hre, mul_one] at this
    simpa [nv] using this
  have hbil : bil e e = n ^ 2 * bil e₀ e₀ := by
    simp only [e, bil_smul_left, bil_smul_right]; ring
  have hδ0 : bil e e ≠ 0 := by
    rw [hbil]
    exact mul_ne_zero (pow_ne_zero _ (hn)) fun h => hne (by rw [h, map_zero])
  set z : Kv v := emb v n * z₀
  have hz : z ^ 2 = ep v δ := by
    change _ = emb v (ik δ)
    rw [hδ, hbil, mul_pow, hz₀, map_mul, map_pow]
  have hns : ∀ x y : OInt k, x ^ 2 - δ * y ^ 2 = 0 → x = 0 ∧ y = 0 := fun x y h => by
    have h0 : tor e (ik x) (ik y) = 0 := by_contra fun h0 => X.div _ h0 (by
      rw [nrd_tor hre, ← hδ]; simpa using congrArg (algebraMap (OInt k) k) h)
    have h1 := congrArg (·.re) h0
    have h2 := congrArg KernelCore.Approx.pure h0
    simp [tor, hre] at h1
    rw [pure_tor hre] at h2
    have he0 : e ≠ 0 := fun h => hδ0 (by rw [h]; simp [bil])
    exact ⟨h1, OInt.coe_eq_zero_iff.1
      ((smul_eq_zero.1 (h2.trans (by ext <;> simp))).resolve_right he0)⟩
  obtain ⟨M, hM, hgap⟩ := exists_gap v (pdeg δ + 2)
  let t : ∀ m, Short v δ z (M * m) := fun m => (nonempty_short hz hns _).some
  obtain ⟨m, m', hlt, hc, hx, hy⟩ := exists_pair t
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have key : ∀ (j d : ℕ), M * (m + r + 1) = j → j = M * m + d → ∀ t₂ : Short v δ z j,
      (t m).c = t₂.c → (t m).c ∣ t₂.x - (t m).x → (t m).c ∣ t₂.y - (t m).y → M ≤ d →
      ∃ (l : ℕ) (x y : OInt k), x ^ 2 - δ * y ^ 2 = pg v ^ (2 * l) ∧
        ‖ep v (pg v)‖ ^ l < ‖2 * ep v x‖ := by
    rintro _ d - rfl t₂ hc hx hy hd
    exact ⟨_, exists_quot hz (t m) t₂ ((pow_le_pow_of_le_one (norm_nonneg _) (nv_pg_lt v).le
      hd).trans_lt (hgap _ (t m).c0 (t m).cB)) hc hx hy⟩
  obtain ⟨l, x, y, hN, hT⟩ := key _ (M * (r + 1)) rfl (by ring) (t _) hc hx hy
    (Nat.le_mul_of_pos_right _ r.succ_pos)
  set P : k := ik (pg v) ^ l
  have hP : P ≠ 0 := pow_ne_zero _ (int_ne_zero (pg_ne v))
  have hnorm : nrd (tor e (P⁻¹ * ik x) (P⁻¹ * ik y)) = 1 := by
    rw [← smul_tor, KernelCore.Algebra.nrd_smul, nrd_tor hre, ← hδ]
    have : ik x ^ 2 - ik δ * ik y ^ 2 = P ^ 2 := by
      have := congrArg (ik (k := k)) hN
      simp only [map_sub, map_mul, map_pow] at this
      rw [this, mul_comm, pow_mul]
    rw [this]; field_simp
  have htr : 1 < nv v (trd (tor e (P⁻¹ * ik x) (P⁻¹ * ik y))) := by
    rw [trd_tor hre, show 2 * (P⁻¹ * ik x) = 2 * ik x / P by ring]
    simp only [nv, P, map_div₀, norm_div, map_pow, norm_pow, map_mul, map_ofNat]
    rw [one_lt_div (pow_pos (nv_pos v (int_ne_zero (pg_ne v))) _)]
    exact hT
  refine ⟨⟨_, hnorm⟩, fun w hw => ?_, htr, fun hu hc' => hcomm hu ?_⟩
  · change At w 1 (tor e _ _)
    rw [← smul_tor]
    refine ((at_tor (he w) x y).smul _).mono (le_of_eq ?_)
    simp only [P, nv, map_inv₀, map_pow, norm_inv, norm_pow]
    rw [show ‖emb w (ik (pg v))‖ = 1 from nv_pg_eq hw]; simp
  · change Commute (tor e _ _) u at hc'
    rw [comm_pure_left, pure_tor hre] at hc'
    have hy0 : P⁻¹ * ik y ≠ 0 := fun h0 => by
      rw [h0] at hnorm htr
      have h1 : (P⁻¹ * ik x) ^ 2 = 1 := by rw [nrd_tor hre] at hnorm; simpa using hnorm
      rw [trd_tor hre] at htr
      have h2 : ‖emb v (P⁻¹ * ik x)‖ = 1 :=
        KernelCore.Algebra.norm_eq_one_of_sq (by rw [← map_pow, h1]; simp)
      simp only [nv, map_mul, map_ofNat, norm_mul] at htr
      simp only [map_mul, norm_mul] at h2
      rw [h2, mul_one] at htr
      exact htr.not_ge KernelCore.Algebra.norm_two_le
    have := hc'.smul_left (P⁻¹ * ik y * n)⁻¹
    rwa [smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hy0 (hn)),
      one_smul] at this

end Ctx

end StrongApproximation

end
