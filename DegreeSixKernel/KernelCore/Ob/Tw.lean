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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Ei.Span
public import DegreeSixKernel.LatticeDecay.Ei.Wang
public import DegreeSixKernel.KernelCore.Ob.Api
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Intertwiners of roots of cubics. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.Ob

open KernelCore

noncomputable section
/-! ## Intertwiners -/

section Tw
variable {D : Type} [Ring D]

/-- The coefficients of `(g(X) - g(y)) / (X - y)`. -/
def cf (g : Cub) (y : D) : Fin 3 → D := ![y * y - g.a • y + g.b • (1 : D), y - g.a • (1 : D), 1]

/-- The powers `1, z, z²`. -/
def pw (z : D) : Fin 3 → D := ![1, z, z * z]

/-- The intertwiner of `y` and `z` for the cubic `g`. -/
def tw (g : Cub) (y z c : D) : D := ∑ l, cf g y l * (c * pw z l)

/-- `g(z)` with scalar multiplications. -/
def evs (g : Cub) (z : D) : D := z * (z * z) - g.a • (z * z) + g.b • z - g.c • (1 : D)

theorem evs_eq (g : Cub) (z : D) : evs g z = ev g z := by
  simp only [evs, ev, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, zsmul_eq_mul]

theorem tw_eq (g : Cub) (y z c : D) :
    tw g y z c = (y * y - g.a • y + g.b • (1 : D)) * c + (y - g.a • (1 : D)) * (c * z) +
      c * (z * z) := by
  simp [tw, cf, pw, Fin.sum_univ_three]

theorem tw_id (g : Cub) (y z c : D) :
    y * tw g y z c - tw g y z c * z = ev g y * c - c * ev g z := by
  rw [← evs_eq, ← evs_eq]
  simp only [tw_eq, evs, sub_mul, mul_sub, add_mul, mul_add, mul_assoc, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]
  module

theorem tw_self (g : Cub) {y c : D} (h : Commute c y) : tw g y y c = c * tw g y y 1 := by
  have m : ∀ w, y * (c * w) = c * (y * w) := fun w ↦ (h.left_comm w).symm
  have m' : y * c = c * y := h.eq.symm
  simp only [tw_eq, sub_mul, mul_sub, add_mul, mul_add, mul_assoc, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, m, m']

/-- The defect of `z` from commuting with `y`, seen through the intertwiner. -/
theorem tw_comm_sub (g : Cub) (y z : D) :
    z * tw g y y 1 - tw g y y z =
      (z * y - y * z) * (y + y - g.a • (1 : D)) + y * (z * y - y * z) := by
  simp only [tw_eq, sub_mul, mul_sub, add_mul, mul_add, mul_assoc, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]
  module

theorem tw_add (g : Cub) (y z c d : D) : tw g y z (c + d) = tw g y z c + tw g y z d := by
  simp only [tw, add_mul, mul_add, Finset.sum_add_distrib]

theorem tw_neg (g : Cub) (y z c : D) : tw g y z (-c) = -tw g y z c := by
  simp [tw]

theorem tw_sum {ι : Type} (g : Cub) (y z : D) (s : Finset ι) (c : ι → D) :
    tw g y z (∑ i ∈ s, c i) = ∑ i ∈ s, tw g y z (c i) :=
  map_sum (AddMonoidHom.mk' (tw g y z) (tw_add g y z)) c s

theorem tw_nsmul (g : Cub) (y z c : D) (n : ℕ) : tw g y z (n • c) = n • tw g y z c :=
  map_nsmul (AddMonoidHom.mk' (tw g y z) (tw_add g y z)) n c

theorem map_tw {E : Type} [Ring E] {G : Type*} [FunLike G D E] [RingHomClass G D E]
    (φ : G) (g : Cub) (y z c : D) : φ (tw g y z c) = tw g (φ y) (φ z) (φ c) := by
  simp [tw_eq]

end Tw

/-! ## The certificate -/

/-- `tr (θ^l * cf g θ n)`. -/
def tau (g : Cub) : Fin 3 → Fin 3 → ℤ :=
  ![![g.b, -2 * g.a, 3], ![3 * g.c, -2 * g.b, g.a], ![g.a * g.c, 3 * g.c - g.a * g.b, g.a ^ 2 - 2 * g.b]]

/-- The sum of the products of dual intertwiners. -/
def cert {R : Type} [CommRing R] (g : Cub) (u : R) : R :=
  ∑ l, ∑ n, tau g l n • (cf g u l * pw u n)

theorem tw_one {R : Type} [CommRing R] (g : Cub) (u : R) :
    tw g u u 1 = 3 * u ^ 2 - 2 * g.a * u + g.b := by
  simp only [tw_eq, zsmul_eq_mul]; ring

theorem cert_eq {R : Type} [CommRing R] (g : Cub) (u : R) :
    cert g u = tw g u u 1 ^ 2 - (6 * u - 2 * g.a) * ev g u := by
  rw [tw_one]
  simp [cert, tau, cf, pw, ev, Fin.sum_univ_three, zsmul_eq_mul]; ring

section Cub
open LatticeDecay.Ei
variable {F A : Type} [Field F] [CharZero F] [DivisionRing A] [Algebra F A] [IsCub F A]

variable (F) in
/-- The Casimir operator. -/
def cas : A →ₗ[F] A := ∑ i, LinearMap.mulLeft F (dl F A i) ∘ₗ LinearMap.mulRight F (ob F A i)

theorem cas_apply (z : A) : cas F z = ∑ i, dl F A i * (z * ob F A i) := by
  simp [cas]

theorem tr_cas (z v : A) :
    tr F (cas F z * v) =
      LinearMap.trace F A (LinearMap.mulLeft F z * LinearMap.mulRight F v) := by
  rw [LinearMap.trace_eq_matrix_trace F (ob F A), cas_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [tr_dl, LinearMap.toMatrix_apply, mul_assoc]

theorem ext_tr {x y : A} (h : ∀ v, tr F (x * v) = tr F (y * v)) : x = y :=
  sub_eq_zero.1 (eq_zero_of_tr (F := F) fun v ↦ by rw [sub_mul, map_sub, h, sub_self])

/-- The Casimir operator is the reduced trace. -/
theorem cas_eq (z : A) : cas F z = tr F z • (1 : A) := by
  have hc : ∀ x y : A, cas F (x * y) = cas F (y * x) := fun x y ↦ ext_tr (F := F) fun v ↦ by
    have e : ∀ x y : A, LinearMap.mulLeft F (x * y) * LinearMap.mulRight F v =
        LinearMap.mulLeft F x * (LinearMap.mulLeft F y * LinearMap.mulRight F v) :=
      fun x y ↦ by ext; simp [mul_assoc]
    rw [tr_cas, tr_cas, e, LinearMap.trace_mul_comm]
    congr 1; ext; simp [mul_assoc]
  have h0 : tr F (cas F (1 : A)) = 9 := by
    rw [cas_apply, map_sum]
    simp [tr_dl]
  have h1 : cas F (1 : A) = (3 : F) • 1 := ext_tr (F := F) fun v ↦ by
    have e : ∀ x y : A, LinearMap.mulLeft F (1 : A) * LinearMap.mulRight F (x * y) =
        LinearMap.mulRight F y * LinearMap.mulRight F x := fun x y ↦ by ext; simp
    have := tr_unique (tr F ∘ₗ LinearMap.mulLeft F (cas F (1 : A))) (fun x y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, tr_cas, e]
      exact LinearMap.trace_mul_comm _ _ _) v
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, h0,
      smul_eq_mul] at this
    rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    linear_combination this / 3
  have := tr_unique (cas F) hc z
  rw [h1, smul_comm] at this
  exact smul_right_injective A (by norm_num : (3 : F) ≠ 0) this

/-- The reduced characteristic polynomial of a noncentral root of `g` is `g`. -/
theorem chi_of_ev {g : Cub} {θ : A} (hn : NonC F θ) (h : ev g θ = 0) :
    tr F θ = g.a ∧ tr F (θ * θ) = g.a ^ 2 - 2 * g.b := by
  have hc := cube_eq_A (F := F) θ
  rw [← evs_eq] at h
  have e : ∀ (n : ℤ) (x : A), n • x = (n : F) • x := fun n x ↦ (Int.cast_smul_eq_zsmul F n x).symm
  simp only [evs, e, ← pow_two, ← pow_succ'] at h
  rw [hc, Algebra.algebraMap_eq_smul_one] at h
  obtain ⟨h1, h2, -⟩ := eq_zero_of_quad hn (a := tr F θ - g.a) (b := g.b - mid F θ)
    (c := nr F θ - g.c) (by rw [← h]; module)
  have ha := sub_eq_zero.1 h1
  have hb := sub_eq_zero.1 h2
  refine ⟨ha, ?_⟩
  rw [hb, mid, ha, ← pow_two]; ring

/-- The table of traces. -/
theorem tr_tau {g : Cub} {θ : A} (hn : NonC F θ) (h : ev g θ = 0) (l n : Fin 3) :
    tr F (pw θ l * cf g θ n) = tau g l n := by
  obtain ⟨L, _, _, f, x, _, _, rfl⟩ := exists_sub (F := F) θ
  obtain ⟨h1, h2⟩ := chi_of_ev hn h
  let t : L →ₗ[F] F := tr F ∘ₗ f.toLinearMap
  have ht : ∀ y, t y = tr F (f y) := fun _ ↦ rfl
  have hx : x ^ 3 - g.a * x ^ 2 + g.b * x - g.c = 0 :=
    f.toRingHom.injective (by simpa [ev] using h)
  have t0 : t 1 = 3 := by simp [ht]
  have t1 : t x = g.a := h1
  have t2 : t (x ^ 2) = g.a ^ 2 - 2 * g.b := by rw [ht, map_pow, pow_two, h2]
  have m : ∀ (n : ℤ) (y : L), t (n * y) = n * t y := fun n y ↦ by
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  have m0 : ∀ n : ℤ, t n = n * 3 := fun n ↦ by rw [← mul_one (n : L), m, t0]
  have t3 : t (x ^ 3) = g.a * t (x ^ 2) - g.b * t x + g.c * 3 := by
    rw [show x ^ 3 = g.a * x ^ 2 - g.b * x + g.c by linear_combination hx]
    simp only [map_add, map_sub, m, m0]
  have t4 : t (x ^ 4) = g.a * t (x ^ 3) - g.b * t (x ^ 2) + g.c * t x := by
    rw [show x ^ 4 = g.a * x ^ 3 - g.b * x ^ 2 + g.c * x by linear_combination x * hx]
    simp only [map_add, map_sub, m]
  have e : tr F (pw (f x) l * cf g (f x) n) = t (pw x l * cf g x n) := by
    rw [ht]; congr 1; fin_cases l <;> fin_cases n <;> simp [pw, cf]
  have ex : ∀ (k : ℕ), t (x ^ k * (x * x - g.a * x + g.b * 1)) =
      t (x ^ (k + 2)) - g.a * t (x ^ (k + 1)) + g.b * t (x ^ k) := fun k ↦ by
    rw [← m, ← m, ← map_sub, ← map_add]; congr 1; ring
  have ex1 : ∀ (k : ℕ), t (x ^ k * (x - g.a * 1)) = t (x ^ (k + 1)) - g.a * t (x ^ k) :=
    fun k ↦ by rw [← m, ← map_sub]; congr 1; ring
  have hp : ∀ l : Fin 3, pw x l = x ^ (l : ℕ) := fun l ↦ by fin_cases l <;> simp [pw, pow_two]
  rw [e, hp]
  fin_cases n
  · change t (_ * (x * x - g.a • x + g.b • (1 : L))) = _
    rw [zsmul_eq_mul, zsmul_eq_mul, ex]
    fin_cases l <;> simp [tau, t0, t1, t2, t3, t4] <;> ring
  · change t (_ * (x - g.a • (1 : L))) = _
    rw [zsmul_eq_mul, ex1]
    fin_cases l <;> simp [tau, t0, t1, t2, t3, t4] <;> ring
  · change t (_ * 1) = _
    fin_cases l <;> simp [tau, t0, t1, t2]

theorem tw_mul_tw (g : Cub) (u θ d c : A) :
    tw g u θ d * tw g θ u c = ∑ l, ∑ n, cf g u l * (d * (pw θ l * cf g θ n * c)) * pw u n := by
  simp only [tw, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

section Sub
variable {L : Type} [Field L] [Algebra F L] (f : L →ₐ[F] A)

theorem map_cf (g : Cub) (u : L) (l : Fin 3) : f (cf g u l) = cf g (f u) l := by
  fin_cases l <;> simp [cf]

theorem map_pw (u : L) (l : Fin 3) : f (pw u l) = pw (f u) l := by
  fin_cases l <;> simp [pw]

/-- The sum of products of dual intertwiners does not depend on `θ`. -/
theorem sum_tw {g : Cub} {θ : A} (hn : NonC F θ) (h : ev g θ = 0) (u : L) :
    ∑ i, tw g (f u) θ (dl F A i) * tw g θ (f u) (ob F A i) = f (cert g u) := by
  simp only [tw_mul_tw, cert, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← cas_apply, cas_eq, tr_tau hn h, map_zsmul, map_mul,
    map_cf, map_pw, Int.cast_smul_eq_zsmul, mul_smul_comm, mul_one, smul_mul_assoc]

/-- The intertwiner as a linear map. -/
def twL (g : Cub) (y z : A) : A →ₗ[F] A where
  toFun := tw g y z
  map_add' := tw_add g y z
  map_smul' c x := by simp [tw, Finset.smul_sum]

theorem tw_one_ne {g : Cub} {u : L} (hn : NonC F (f u)) : tw g u u 1 ≠ 0 := fun h ↦ by
  have := congrArg f h
  rw [tw_one, map_zero] at this
  have h3 := (eq_zero_of_quad hn (a := 3) (b := -2 * g.a) (c := g.b) (by
    rw [← this]; simp [Algebra.smul_def, map_ofNat]; noncomm_ring)).1
  norm_num at h3

theorem mem_range_gen (hL : Module.finrank F L = 3) {u : L} (hn : NonC F (f u)) {z : A}
    (hz : Commute (f u) z) : ∃ y, f y = z := by
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  let C := (Subalgebra.centralizer F {z}).comap f
  have hC : ∀ y, y ∈ C ↔ Commute (f y) z := fun y ↦ by
    simp [C, Subalgebra.mem_centralizer_iff, Commute, SemiconjBy, eq_comm]
  have htop : C = ⊤ := ((Subalgebra.isSimpleOrder_of_finrank_prime F L
    (hL ▸ Nat.prime_three)).eq_bot_or_eq_top C).resolve_left fun hb ↦ by
    have : u ∈ C := (hC u).2 hz
    rw [hb, Algebra.mem_bot] at this
    obtain ⟨a, rfl⟩ := this
    exact hn ⟨a, (f.commutes a).symm⟩
  exact mem_range_of_comm f hL fun y ↦ ((hC y).1 (htop ▸ Algebra.mem_top)).eq

/-- The projection onto the subfield generated by `u`. -/
theorem exists_proj (hL : Module.finrank F L = 3) {g : Cub} {u : L} (hn : NonC F (f u))
    (hu : ev g u = 0) : ∃ r : A →ₗ[F] L, (∀ y, r (f y) = y) ∧
      ∀ z, f (r z) = tw g (f u) (f u) z * f (tw g u u 1)⁻¹ := by
  obtain ⟨r, hr⟩ := f.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 f.toRingHom.injective)
  have hr' : ∀ y, r (f y) = y := LinearMap.congr_fun hr
  have hd := tw_one_ne f (g := g) hn
  have hu' : ev g (f u) = 0 := by
    rw [← evs_eq] at hu ⊢; simpa [evs] using congrArg f hu
  refine ⟨r ∘ₗ LinearMap.mulRight F (f (tw g u u 1)⁻¹) ∘ₗ twL g (f u) (f u), fun y ↦ ?_,
    fun z ↦ ?_⟩
  · change r (tw g (f u) (f u) (f y) * _) = y
    rw [← map_tw, ← map_mul, hr', show tw g u u y = y * tw g u u 1 from tw_self g (Commute.all _ _),
      mul_inv_cancel_right₀ hd]
  · change f (r (tw g (f u) (f u) z * _)) = _
    have hc : Commute (f u) (tw g (f u) (f u) z) := by
      have := tw_id g (f u) (f u) z
      rw [hu', zero_mul, mul_zero, sub_zero, sub_eq_zero] at this
      exact this
    obtain ⟨y, hy⟩ := mem_range_gen f hL hn (hc.mul_right ((Commute.all u (tw g u u 1)⁻¹).map f))
    rw [← hy, hr']

end Sub
end Cub

end

end KernelCore.Ob
end
