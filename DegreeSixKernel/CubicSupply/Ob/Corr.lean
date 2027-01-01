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
public import DegreeSixKernel.CubicSupply.Ob.Spl
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The correction at an auxiliary prime -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
variable {Z : Setup} {v : Place} {I : Invol Z} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}
  {f : Cub} {e : ℕ}

/-! ## Norms and coordinates -/

theorem ev_eq {R : Type} [CommRing R] (f : Cub) (z : R) : ev f z = cv f z := by
  simp only [ev, cv, cub, Int.cast_neg]; ring

theorem ev_map (F : Cf f L w) (ψ : L →ₐ[ℚ] Z.D) : ev f (ψ w) = 0 := by
  have : ev f (w : L) = 0 := (ev_eq f _).trans F.rtL
  have h := congrArg ψ this
  simpa [ev, map_ofNat] using h

/-- `x₀ + x₁ w + x₂ w²` over `k0`. -/
def el3 (w : 𝓞 L) (x₀ x₁ x₂ : K0 I) : EE I L :=
  upq I.r L x₀ + upq I.r L x₁ * ofq (w : L) + upq I.r L x₂ * ofq ((w : L) ^ 2)

theorem el3_re (x₀ x₁ x₂ : K0 I) : (el3 w x₀ x₁ x₂).re = el (w : L) (x₀.re : L) x₁.re x₂.re := by
  simp only [el3, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, ofq_re, ofq_im, el, upq, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]; ring
theorem el3_im (x₀ x₁ x₂ : K0 I) : (el3 w x₀ x₁ x₂).im = el (w : L) (x₀.im : L) x₁.im x₂.im := by
  simp only [el3, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, ofq_re, ofq_im, el, upq, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]; ring

theorem exists_el3 (F : Cf f L w) (z : EE I L) : ∃ x₀ x₁ x₂ : K0 I, z = el3 w x₀ x₁ x₂ := by
  obtain ⟨i, j, k, h⟩ := F.el_ex z.re
  obtain ⟨i', j', k', h'⟩ := F.el_ex z.im
  exact ⟨⟨i, i'⟩, ⟨j, j'⟩, ⟨k, k'⟩, QuadraticAlgebra.ext (by rw [el3_re]; exact h)
    (by rw [el3_im]; exact h')⟩

theorem emb_upq (M : QMod I w) (z : K0 I) : emb M (upq I.r L z) = kq I z := by
  rw [kq_eq, emb_apply]
  change M.ψ (z.re : L) + M.ψ (z.im : L) * I.s = _
  rw [map_ratCast, map_ratCast, eq_ratCast, eq_ratCast]

theorem emb_el3 (M : QMod I w) (x₀ x₁ x₂ : K0 I) :
    emb M (el3 w x₀ x₁ x₂) = lin3 (M.ψ w) (kq I x₀) (kq I x₁) (kq I x₂) := by
  simp only [el3, lin3, map_add, map_mul, map_pow, emb_upq, emb_ofq]

theorem QM.nrd_cjq (Q : QM I w) (z : EE I L) : nrdQ (Q.e (cjq z)) = nrdQ (Q.e z) := by
  have := congrArg nrdQ (j_emb Q.M z)
  rw [map_mul, map_mul, mul_comm] at this
  exact (mul_right_cancel₀ (nrd_ne (j_ne_of Q.w0)) this).symm

theorem QM.nrd_sq (Q : QM I w) (h3 : finrank ℚ L = 3) (z : EE I L) :
    nrdQ (Q.e z) ^ 2 = Algebra.norm ℚ (nmq z) ^ 2 := by
  rw [← nrd_emb' h3 Q.M.ψ, ← emb_ofq, ← mul_cjq, map_mul, map_mul, Q.nrd_cjq, sq]

theorem gq_of_sq {q : ℚ} (h : GQ v 0 (q ^ 2)) : GQ v 0 q := by
  unfold GQ at *
  rw [vdeep_zero_iff] at *
  rw [Rat.cast_pow, map_pow] at h
  by_contra h'
  exact absurd h (not_le.2 (one_lt_pow₀ (not_le.1 h') two_ne_zero))

/-! ## Arithmetic of the entries -/

/-- The entries of `α⁻¹ g β g⁻¹` in one plane are integral. -/
def Ent (v : Place) (w a₀ a₁ b₀ b₁ : Kv v) : Prop :=
  VDeep v 0 (a₀⁻¹ * (b₀ * (1 + w) - b₁ * w)) ∧
  VDeep v 0 ((1 + w) * w * (a₀⁻¹ * (b₁ - b₀))) ∧
  VDeep v 0 (a₁⁻¹ * (b₀ - b₁)) ∧
  VDeep v 0 (a₁⁻¹ * (b₁ * (1 + w) - b₀ * w))

theorem Ex.vdm {m n : ℕ} {x : Kv v} (h : Ex v m x) (hle : n ≤ m) : VDeep v n x :=
  vd_mono h.vd (by exact_mod_cast hle)

theorem ent_of {i : ℕ} {w a₀ a₁ b₀ b₁ : Kv v} (ha₀ : Ex v i a₀) (ha₁ : Ex v 0 a₁)
    (hb₀ : VDeep v 0 b₀) (hb₁ : VDeep v 0 b₁) (hw : VDeep v 0 w)
    (h1 : VDeep v i (b₀ * (1 + w))) (h2 : VDeep v i (b₁ * w)) :
    Ent v w a₀ a₁ b₀ b₁ := by
  have hh := vd_add vdeep_one hw
  refine ⟨ha₀.div (vd_sub h1 h2), ?_, vd_mul' ha₁.inv (vd_sub hb₀ hb₁),
    vd_mul' ha₁.inv (vd_sub (vd_mul' hb₁ hh) (vd_mul' hb₀ hw))⟩
  rw [show (1 + w) * w * (a₀⁻¹ * (b₁ - b₀)) = a₀⁻¹ * ((1 + w) * (b₁ * w) - w * (b₀ * (1 + w))) by
    ring]
  exact ha₀.div (vd_sub (vd_mul0 hh h2) (vd_mul0 hw h1))

theorem ent_zero {w a₀ a₁ b₀ b₁ : Kv v} (ha₀ : Ex v 0 a₀) (ha₁ : Ex v 0 a₁)
    (hb₀ : Ex v 0 b₀) (hb₁ : Ex v 0 b₁) (hw : VDeep v 0 w) : Ent v w a₀ a₁ b₀ b₁ :=
  ent_of ha₀ ha₁ hb₀.vd0 hb₁.vd0 hw (vd_mul' hb₀.vd0 (vd_add vdeep_one hw))
    (vd_mul' hb₁.vd0 hw)

theorem Ex.pow1 {x : Kv v} (h : Ex v 1 x) (k : ℕ) : Ex v k (x ^ k) := h.pow k |>.congr (one_mul k)
theorem Ex.pow0 {x : Kv v} (h : Ex v 0 x) (k : ℕ) : Ex v 0 (x ^ k) := h.pow k |>.congr (zero_mul k)
theorem Ex.mul0 {m : ℕ} {x y : Kv v} (h : Ex v m x) (h' : Ex v 0 y) : Ex v m (x * y) := h.mul h'
theorem Ex.mul0' {m : ℕ} {x y : Kv v} (h : Ex v 0 x) (h' : Ex v m y) : Ex v m (x * y) :=
  (h.mul h').congr (zero_add m)

/-- Values of `1 + (π - 1) f`. -/
theorem ex_gam1 {p t : Kv v} (hp : Ex v 1 p) (ht : VDeep v 2 (t - 1)) :
    Ex v 1 (1 + (p - 1) * t) := by
  refine hp.near ?_
  rw [show 1 + (p - 1) * t - p = (p - 1) * (t - 1) by ring]
  exact vd_mul0 (vd_sub hp.vd0 vdeep_one) ht

theorem ex_gam0 {p t : Kv v} (hp : VDeep v 0 p) (ht : VDeep v 2 t) :
    Ex v 0 (1 + (p - 1) * t) := by
  refine ex_one.near0 ?_
  rw [add_sub_cancel_left]
  exact vd_mono (vd_mul0 (vd_sub hp vdeep_one) ht) (by norm_num)

/-! ## The order -/

namespace Spl
variable (S : Spl I w f v e) (Q : QM I w)

/-- `h w` in the plane `i`. -/
def nv (_ : QM I w) (i : Fin 3) : Kv v := (1 + S.φ i w) * S.φ i w

/-- The entries in each plane are integral. -/
def MO (a b : EE I L) : Prop := ∀ i, VDeep v 0 (S.P i a) ∧
  VDeep v 0 (S.nv Q i * S.P i b) ∧ VDeep v 0 (S.N i b) ∧ VDeep v 0 (S.N i a)

/-- The order of elements with integral entries. -/
def Ord' : Set Z.D := {x | ∃ a b, S.MO Q a b ∧ x = Q.qm a b}

theorem nn_eq (i : Fin 3) : S.φ i Q.nn = S.nv Q i := by simp [nv]

theorem nn_vd (i : Fin 3) : VDeep v 0 (S.nv Q i) := by
  rw [nv]; exact vd_mul' (vd_add vdeep_one (S.int i)) (S.int i)

variable {S Q}

theorem MO.mul' {a b c d : EE I L} {n : L} (hn : ∀ i, S.φ i n = S.nv Q i)
    (h : S.MO Q a b) (h' : S.MO Q c d) :
    S.MO Q (a * c + ofq n * (b * cjq d)) (a * d + b * cjq c) := fun i => by
  obtain ⟨a0, b0, b1, a1⟩ := h i
  obtain ⟨c0, d0, d1, c1⟩ := h' i
  rw [← hn] at b0 d0 ⊢
  simp only [map_add, map_mul, P_ofq, N_ofq, P_cjq, N_cjq, N_mul, N_add]
  refine ⟨vd_add (vd_mul' a0 c0) ?_, ?_, vd_add (vd_mul' a1 d1) (vd_mul' b1 c0),
    vd_add (vd_mul' a1 c1) ?_⟩
  · rw [← mul_assoc]; exact vd_mul' b0 d1
  · rw [mul_add, mul_left_comm, ← mul_assoc (S.φ i n) (S.P i b)]
    exact vd_add (vd_mul' a0 d0) (vd_mul' b0 c1)
  · rw [mul_left_comm]; exact vd_mul' b1 d0

theorem MO.mul {a b c d : EE I L} (h : S.MO Q a b) (h' : S.MO Q c d) :
    S.MO Q (a * c + ofq Q.nn * (b * cjq d)) (a * d + b * cjq c) := h.mul' (S.nn_eq Q) h'

theorem mo_e {a : EE I L} (h : ∀ i, VDeep v 0 (S.P i a) ∧ VDeep v 0 (S.N i a)) : S.MO Q a 0 :=
  fun i => ⟨(h i).1, by simpa using vdeep_null 0, by rw [N_zero]; exact vdeep_null 0, (h i).2⟩

theorem mem_e {a : EE I L} (h : ∀ i, VDeep v 0 (S.P i a) ∧ VDeep v 0 (S.N i a)) :
    Q.e a ∈ S.Ord' Q := ⟨a, 0, mo_e h, (Q.qm_zero a).symm⟩

theorem mem_ofq {x : L} (h : ∀ i, VDeep v 0 (S.φ i x)) : Q.M.ψ x ∈ S.Ord' Q := by
  rw [← emb_ofq]; exact mem_e fun i => by rw [P_ofq, N_ofq]; exact ⟨h i, h i⟩

theorem mem_s : I.s ∈ S.Ord' Q := by
  rw [← emb_omq Q.M]
  refine mem_e fun i => ⟨?_, ?_⟩
  · rw [P, chq_omq]; exact S.hσ'.vd0
  · rw [N, P, chq_cjq]; simpa [omq] using vd_neg S.hσ'.vd0

theorem mem_t : I.tOf Q.M.g ∈ S.Ord' Q := by
  refine ⟨_, _, fun i => ?_, Q.t_eq⟩
  rw [P_ofq, P_ofq, N_ofq, N_ofq, map_add, map_mul, map_one, map_ofNat]
  have h1 := vd_add vdeep_one (vd_mul' (vdeep_ofNat 2) (S.int i))
  exact ⟨h1, vd_mul' (S.nn_vd Q i) (vdeep_ofNat 2), vdeep_ofNat 2, h1⟩

variable (S Q)

theorem bd_L : ∃ k : ℕ, ∀ y : L, (∀ i, VDeep v 0 (S.φ i y)) → GD v (-k) (Q.M.ψ y) := by
  obtain ⟨k, hk⟩ := exists_gd_all (v := v) fun i : Fin 2 => Q.M.ψ ((w : L) ^ (i.1 + 1))
  have h1 : GD v (-k) (Q.M.ψ w) := by simpa using hk 0
  have h2 : GD v (-k) (Q.M.ψ ((w : L) ^ 2)) := by simpa using hk 1
  refine ⟨k, fun y hy => ?_⟩
  obtain ⟨i, j, l, rfl⟩ := S.F.el_ex y
  obtain ⟨a, b, c⟩ := S.coef hy
  have c' : ∀ (q : ℚ) (x : L), Q.M.ψ ((q : L) * x) = q • Q.M.ψ x := fun q x => by
    rw [← Rat.smul_def, map_smul]
  rw [el, map_add, map_add, c', c', show (i : L) = i • (1 : L) by simp, map_smul, map_one]
  exact (((GQ.smul1 a).mono (by omega)).add (gd_congr (GD.smul b h1) (zero_add _))).add
    (gd_congr (GD.smul c h2) (zero_add _))

theorem bd_E (G : GoodPl I v) : ∃ k : ℕ, ∀ z : EE I L,
    (∀ i, VDeep v 0 (S.P i z) ∧ VDeep v 0 (S.N i z)) → GD v (-k) (Q.e z) := by
  obtain ⟨k, hk⟩ := S.bd_L Q
  exact ⟨k, fun z hz => (hk _ fun i => (S.coef2 G hz i).1).add
    (gd_congr (GD.mul (hk _ fun i => (S.coef2 G hz i).2) G.s.2.1) (add_zero _))⟩

theorem bd (G : GoodPl I v) : ∃ k : ℕ, ∀ x ∈ S.Ord' Q, GD v (-k) x := by
  obtain ⟨k, hk⟩ := S.bd_E Q G
  obtain ⟨l, hl⟩ := exists_gd (v := v) (Q.e (ofq Q.nn⁻¹) * Q.jj)
  refine ⟨k + l, ?_⟩
  rintro _ ⟨a, b, h, rfl⟩
  have h1 := hk a fun i => ⟨(h i).1, (h i).2.2.2⟩
  have h2 := hk (ofq Q.nn * b) fun i => by
    rw [map_mul, N_mul, P_ofq, N_ofq, nn_eq]
    exact ⟨(h i).2.1, vd_mul' (S.nn_vd Q i) (h i).2.2.1⟩
  have h3 : Q.e b * Q.jj = Q.e (ofq Q.nn * b) * (Q.e (ofq Q.nn⁻¹) * Q.jj) := by
    rw [← mul_assoc, ← map_mul, mul_right_comm, ← ofq_mul, mul_inv_cancel₀ Q.nn0, ofq_one,
      one_mul]
  rw [QM.qm, h3]
  exact (h1.mono (by omega)).add (gd_congr (GD.mul h2 hl) (by push_cast; ring))

theorem exists_base (G : GoodPl I v) : ∃ x y, Pr Q.M v x y ∧ Gen I v (span v (S.Ord' Q)) x := by
  obtain ⟨k, hk⟩ := S.bd Q G
  refine Q.exists_pr G hk (map_one Q.e ▸ mem_e fun i => by
    rw [map_one, N_one]; exact ⟨vdeep_one, vdeep_one⟩) ?_ mem_s mem_t
    fun z => mem_ofq fun i => S.vd_coe i z
  rintro _ ⟨a, b, h, rfl⟩ _ ⟨c, d, h', rfl⟩
  exact ⟨_, _, h.mul h', Q.qm_mul a b c d⟩

end Spl

end

end CubicSupply.Ob
end
