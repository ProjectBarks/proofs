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
public import DegreeSixKernel.CubicSupply.Ob.Corr
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Correction elements at an auxiliary prime -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
variable {Z : Setup} {v : Place} {I : Invol Z} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}
  {f : Cub} {e : ℕ} {V : Finset Place} {k : ℕ}

theorem cl_one (E : Eich I V k) (v : Place) : E.cl v 1 = 1 := by
  have := E.cl_mul v 1 1 unc_one unc_one
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem cl_pow (E : Eich I V k) (v : Place) {x : Z.D} (hx : UnC I x) (n : ℕ) :
    E.cl v (x ^ n) = E.cl v x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cl_one]
  | succ n ih => rw [pow_succ, pow_succ, E.cl_mul v _ _ (unc_pow hx n) hx, ih]

theorem cl_inv (E : Eich I V k) (v : Place) {x : Z.D} (hx : UnC I x) :
    E.cl v x⁻¹ = (E.cl v x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← E.cl_mul v _ _ hx (unc_inv hx), mul_inv_cancel₀ hx.2,
    cl_one])

theorem map_cjq_nm3 (f : Cub) (x₀ x₁ x₂ : K0 I) :
    cjq (nm3 f x₀ x₁ x₂) = nm3 f (cjq x₀) (cjq x₁) (cjq x₂) := by
  let c : K0 I →+* K0 I :=
    { toFun := cjq, map_one' := cjq_one, map_mul' := cjq_mul, map_zero' := cjq_ofq 0,
      map_add' := cjq_add }
  exact map_nm3 c _ _ _ _

theorem cjq_el3 (x₀ x₁ x₂ : K0 I) :
    cjq (el3 w x₀ x₁ x₂) = el3 w (cjq x₀) (cjq x₁) (cjq x₂) := by
  simp only [el3, cjq_add, cjq_mul, cjq_ofq, upq_cjq]

theorem corr_id {a b x y g : Z.D} (hx : x ≠ 0) (hg : g ≠ 0) :
    (a * x)⁻¹ * g * (b * y) = x⁻¹ * (a⁻¹ * (g * b * g⁻¹)) * x * (x⁻¹ * g * y) := by
  rw [mul_inv_rev]
  simp only [mul_assoc, mul_inv_cancel_left₀ hx, inv_mul_cancel_left₀ hg]

theorem corr_nrd {a b x y : Z.D} (g : Z.G) :
    (nrdQ ((a * x)⁻¹ * val g * (b * y)))⁻¹ ^ 2 =
      (nrdQ (x⁻¹ * val g * y))⁻¹ ^ 2 * (nrdQ a ^ 2 / nrdQ b ^ 2) := by
  simp only [map_mul, nrdQ_inv, nrdQ_val, mul_one]
  field_simp

theorem corr_conj {a x z : Z.D} (ha : a ≠ 0) (h : Commute z a) :
    (a * x)⁻¹ * z * (a * x) = x⁻¹ * z * x := by
  rw [mul_inv_rev, show x⁻¹ * a⁻¹ * z * (a * x) = x⁻¹ * (a⁻¹ * (z * a)) * x by
    simp only [mul_assoc], h.eq, inv_mul_cancel_left₀ ha]

/-- `z` has exact depths `m i`, `n i` in each plane. -/
def Spl.Dp3 (S : Spl I w f v e) (z : EE I L) (m n : Fin 3 → ℕ) : Prop :=
  ∀ i, Ex v (m i) (S.P i z) ∧ Ex v (n i) (S.N i z)

namespace Spl
variable (S : Spl I w f v e) (Q : QM I w) (E : Eich I V k)

theorem K_eq : S.K = chk S.σ S.hσ := rfl

variable {S} in
theorem Dp3.mul {z u : EE I L} {m n m' n' : Fin 3 → ℕ} (h : S.Dp3 z m n) (h' : S.Dp3 u m' n') :
    S.Dp3 (z * u) (fun i => m i + m' i) (fun i => n i + n' i) := fun i => by
  rw [map_mul, N_mul]; exact ⟨(h i).1.mul (h' i).1, (h i).2.mul (h' i).2⟩

variable {S} in
theorem Dp3.pow {z : EE I L} {m n : Fin 3 → ℕ} (h : S.Dp3 z m n) (j : ℕ) :
    S.Dp3 (z ^ j) (fun i => m i * j) (fun i => n i * j) := fun i => by
  rw [map_pow, N_pow]; exact ⟨(h i).1.pow j, (h i).2.pow j⟩

variable {S} in
theorem Dp3.cjq {z : EE I L} {m n : Fin 3 → ℕ} (h : S.Dp3 z m n) : S.Dp3 (cjq z) n m :=
  fun i => by rw [N_cjq]; exact ⟨(h i).2, (h i).1⟩

variable {S} in
theorem Dp3.congr {z : EE I L} {m n m' n' : Fin 3 → ℕ} (h : S.Dp3 z m n) (hm : m = m')
    (hn : n = n') : S.Dp3 z m' n' := hm ▸ hn ▸ h

variable {S} in
theorem Dp3.nmq_ne {z : EE I L} {m n : Fin 3 → ℕ} (h : S.Dp3 z m n) : nmq z ≠ 0 := fun h0 =>
  ((h 0).1.mul (h 0).2).ne (by rw [P_mul_N, h0, map_zero])

variable {S} in
theorem Dp3.norm {z : EE I L} {m n : Fin 3 → ℕ} (h : S.Dp3 z m n) :
    Ex v (m 0 + n 0 + (m 1 + n 1) + (m 2 + n 2)) ((Algebra.norm ℚ (nmq z) : ℚ) : Kv v) := by
  rw [S.norm_eq, ← P_mul_N, ← P_mul_N, ← P_mul_N]
  exact (((h 0).1.mul (h 0).2).mul ((h 1).1.mul (h 1).2)).mul ((h 2).1.mul (h 2).2)

theorem P_el3 (i : Fin 3) (x₀ x₁ x₂ : K0 I) :
    S.P i (el3 w x₀ x₁ x₂) = el (S.φ i w) (S.K x₀) (S.K x₁) (S.K x₂) := by
  rw [el3, map_add, map_add, map_mul, map_mul, P_upq, P_upq, P_upq, P_ofq, P_ofq, map_pow, el]

theorem K_nm3 (x₀ x₁ x₂ : K0 I) : S.K (nm3 f x₀ x₁ x₂) =
    S.P 0 (el3 w x₀ x₁ x₂) * S.P 1 (el3 w x₀ x₁ x₂) * S.P 2 (el3 w x₀ x₁ x₂) := by
  rw [map_nm3, S.nm3_roots, P_el3, P_el3, P_el3]

/-- The class of an element of `L(√r)` is determined by its depths. -/
theorem cl_of (hv : v ∈ E.Aux) (G : GoodPl I v) {z : EE I L} {m n : Fin 3 → ℕ}
    (h : S.Dp3 z m n) {c : K0 I} (h1 : Ex v (m 0 + m 1 + m 2) (S.K c))
    (h2 : Ex v (n 0 + n 1 + n 2) (S.K (cjq c))) : E.cl v (Q.e z) = E.cn v c := by
  obtain ⟨x₀, x₁, x₂, rfl⟩ := exists_el3 S.F z
  have k1 : Ex v (m 0 + m 1 + m 2) (S.K (nm3 f x₀ x₁ x₂)) := by
    rw [S.K_nm3]; exact ((h 0).1.mul (h 1).1).mul (h 2).1
  have k2 : Ex v (n 0 + n 1 + n 2) (S.K (cjq (nm3 f x₀ x₁ x₂))) := by
    rw [map_cjq_nm3, S.K_nm3, ← cjq_el3]; exact ((h 0).2.mul (h 1).2).mul (h 2).2
  change E.cl v (emb Q.M _) = _
  rw [emb_el3, E.cl_nm v f _ _ _ _ (poly_eq_pol f ▸ S.F.nr.irreducible) (Q.M.cs _)
    (ev_map S.F _) (fun h0 => k1.ne (by rw [h0, map_zero]))]
  exact cn_congr' E hv G S.hσ S.hσ' h1 h2 k1 k2

/-- An approximate idempotent of `k0`. -/
theorem exists_eps : ∃ ε : K0 I, VDeep v 2 (S.K ε - 1) ∧ VDeep v 2 (S.K (cjq ε)) := by
  obtain ⟨q, hq⟩ := exists_rat_near (v := v) (2 * S.σ)⁻¹ 4
  obtain ⟨q', hq'⟩ := exists_rat_near (v := v) (2⁻¹ : Kv v) 4
  have hσ0 := S.hσ'.ne
  have hq1 : VDeep v 2 ((q : Kv v) * S.σ - 2⁻¹) := by
    rw [show (q : Kv v) * S.σ - 2⁻¹ = S.σ * (q - (2 * S.σ)⁻¹) by field_simp]
    exact vd_mono (vd_mul0 S.hσ'.vd0 (vd_swap hq)) (by norm_num)
  have hq2 : VDeep v 2 ((q' : Kv v) - 2⁻¹) := vd_mono (vd_swap hq') (by norm_num)
  refine ⟨⟨q', q⟩, ?_, ?_⟩
  · rw [K_eq, chk_apply]
    convert vd_add hq2 hq1 using 1; ring
  · rw [K_eq, chk_cjq]
    convert vd_sub hq2 hq1 using 1; ring

/-- An element that is a uniformizer at the first character of plane `l` only. -/
theorem exists_gam (hv : v ∈ E.Aux) (G : GoodPl I v) (h1 : Ex v 1 (S.K (E.π v)))
    (h2 : Ex v 0 (S.K (cjq (E.π v)))) (l : Fin 3) :
    ∃ γ : EE I L, S.Dp3 γ (fun i => if i = l then 1 else 0) (fun _ => 0) ∧
      E.cl v (Q.e γ) = E.cn v (E.π v) ∧ E.cl v (Q.e (cjq γ)) = E.cn v (star (E.π v)) := by
  classical
  have ht : ∀ i : Fin 3, VDeep v 0 (if i = l then (1 : Kv v) else 0) := fun i => by
    split_ifs; exacts [vdeep_one, vdeep_null 0]
  obtain ⟨y, hy⟩ := S.approx (fun i => if i = l then 1 else 0) ht 2
  obtain ⟨ε, e1, e2⟩ := S.exists_eps
  have e1' : VDeep v 0 (S.K ε) := (ex_one.near0 (vd_mono e1 (by norm_num))).vd0
  let γ : EE I L := 1 + (upq I.r L (E.π v) - 1) * (upq I.r L ε * ofq y)
  have hP : ∀ i, S.P i γ = 1 + (S.K (E.π v) - 1) * (S.K ε * S.φ i y) := fun i => by
    simp only [γ]; rw [map_add, map_mul, map_mul, map_sub, map_one, P_upq, P_upq, P_ofq]
  have hd : S.Dp3 γ (fun i => if i = l then 1 else 0) (fun _ => 0) := fun i => by
    have hyi := hy i
    have hy0 : VDeep v 0 (S.φ i y) := by
      simpa using vd_add (vd_mono hyi (by norm_num)) (ht i)
    constructor
    · rw [hP]
      by_cases hil : i = l
      · subst hil
        simp only [if_true] at hyi ⊢
        refine ex_gam1 h1 ?_
        rw [show S.K ε * S.φ i y - 1 = S.K ε * (S.φ i y - 1) + (S.K ε - 1) by ring]
        exact vd_add (vd_mul0 e1' hyi) e1
      · simp only [hil, if_false, sub_zero] at hyi ⊢
        exact ex_gam0 h1.vd0 (vd_mul0 e1' hyi)
    · simp only [γ]; rw [N_add, N_mul, N_mul, N_sub, N_one, N_upq, N_upq, N_ofq]
      exact ex_gam0 h2.vd0 (vd_mul0' e2 hy0)
  have hs : (if (0 : Fin 3) = l then 1 else 0) + (if (1 : Fin 3) = l then 1 else 0) +
      (if (2 : Fin 3) = l then 1 else 0) = 1 := by fin_cases l <;> rfl
  refine ⟨γ, hd, S.cl_of Q E hv G hd (h1.congr hs.symm) h2, ?_⟩
  rw [star_eq]
  exact S.cl_of Q E hv G hd.cjq h2 (by rw [cjq_cjq]; exact h1.congr hs.symm)

/-! ## The corrected pair -/

theorem mo_corr {α β : EE I L} (hα : nmq α ≠ 0)
    (h : ∀ i, Ent v (S.φ i w) (S.P i α) (S.N i α) (S.P i β) (S.N i β)) :
    (Q.e α)⁻¹ * (val Q.M.g * Q.e β * val Q.M.g⁻¹) ∈ S.Ord' Q := by
  rw [Q.conj_e, ← emb_ivq _ hα, Q.e_mul_qm]
  refine ⟨_, _, fun i => ?_, rfl⟩
  have hh : S.φ i Q.hh = 1 + S.φ i w := by rw [map_add, map_one]
  rw [QM.c0, map_mul, map_sub, map_mul, map_mul, P_ivq S i hα, P_ofq, P_ofq, P_cjq,
    map_mul, map_sub, P_ivq S i hα, P_cjq, N_mul, N_sub, N_ivq S i hα, N_cjq,
    N_mul, N_sub, N_mul, N_mul, N_ivq S i hα, N_ofq, N_ofq, N_cjq, hh]
  exact h i

theorem uv_corr {x y : Z.D} (hx : Pr Q.M v x y) (hg : Gen I v (span v (S.Ord' Q)) x)
    {α β : EE I L} (hα : nmq α ≠ 0) (hβ : nmq β ≠ 0) {m : ℕ}
    (n1 : Ex v m ((Algebra.norm ℚ (nmq α) : ℚ) : Kv v))
    (n2 : Ex v m ((Algebra.norm ℚ (nmq β) : ℚ) : Kv v))
    (h : ∀ i, Ent v (S.φ i w) (S.P i α) (S.N i α) (S.P i β) (S.N i β)) :
    Pr Q.M v (Q.e α * x) (Q.e β * y) := by
  have ua := unc_emb Q.M hα
  have ub := unc_emb Q.M hβ
  obtain ⟨a, b, h1, e1⟩ := S.mo_corr Q hα h
  have hin := hg.left (a := (Q.e α)⁻¹ * (val Q.M.g * Q.e β * val Q.M.g⁻¹)) fun _ hy =>
    span_left (fun _ hb => mem_span (by
      obtain ⟨c, d, h2, rfl⟩ := hb
      exact ⟨_, _, h1.mul h2, by rw [e1, Q.qm_mul]⟩)) hy
  refine ⟨unc_mul ua hx.ux, unc_mul ub hx.uy, uv_of (mul_ne_zero (mul_ne_zero
    (inv_ne_zero (mul_ne_zero ua.2 hx.ux.2)) (val_ne _)) (mul_ne_zero ub.2 hx.uy.2)) ?_
    (gq_of_sq ?_), fun z => ?_⟩
  · rw [corr_id hx.ux.2 (val_ne Q.M.g), ← Ord.val_inv]; exact gd_mul0 hin hx.g.2.1
  · rw [corr_nrd, Q.nrd_sq S.F.deg, Q.nrd_sq S.F.deg]
    refine gq_mul0 (by rw [sq]; exact gq_mul0 hx.g.nrd hx.g.nrd) ?_
    unfold GQ
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_pow, div_eq_inv_mul]
    exact (n2.pow 2).div (n1.pow 2).vd
  · rw [corr_conj ua.2 (by rw [← emb_ofq]; exact emb_comm _ _ _)]; exact hx.o z

/-- The corrected pairs at an auxiliary prime. -/
theorem exists_corr (hv : v ∈ E.Aux) (G : GoodPl I v) (h1 : Ex v 1 (S.K (E.π v)))
    (h2 : Ex v 0 (S.K (cjq (E.π v)))) :
    ∃ x y, Pr Q.M v x y ∧ ∀ i i', i < e → i' < e → ∃ x' y', Pr Q.M v x' y' ∧
      E.cl v x' = E.cl v x * E.cn v (E.π v) ^ (i + i') ∧
      E.cl v y' = E.cl v y * (E.cn v (star (E.π v)) ^ i * E.cn v (E.π v) ^ i') := by
  obtain ⟨x, y, hx, hg⟩ := S.exists_base Q G
  obtain ⟨γ, dγ, cγ, cγ'⟩ := S.exists_gam Q E hv G h1 h2 0
  obtain ⟨δ, dδ, cδ, -⟩ := S.exists_gam Q E hv G h1 h2 1
  have uγ := unc_emb Q.M dγ.nmq_ne
  have uγ' := unc_emb Q.M dγ.cjq.nmq_ne
  have uδ := unc_emb Q.M dδ.nmq_ne
  refine ⟨x, y, hx, fun i j hi hj => ?_⟩
  have dα : S.Dp3 (γ ^ i * δ ^ j) ![i, j, 0] ![0, 0, 0] :=
    ((dγ.pow i).mul (dδ.pow j)).congr (by ext l; fin_cases l <;> simp)
      (by ext l; fin_cases l <;> simp)
  have dβ : S.Dp3 (cjq γ ^ i * δ ^ j) ![0, j, 0] ![i, 0, 0] :=
    ((dγ.cjq.pow i).mul (dδ.pow j)).congr (by ext l; fin_cases l <;> simp)
      (by ext l; fin_cases l <;> simp)
  refine ⟨_, _, S.uv_corr Q hx hg dα.nmq_ne dβ.nmq_ne (m := i + j)
    (dα.norm.congr (by simp)) (dβ.norm.congr (by simp)) fun l => ?_, ?_, ?_⟩
  · obtain ⟨a0, a1⟩ := dα l
    obtain ⟨b0, b1⟩ := dβ l
    have hw := S.int l
    fin_cases l
    · exact ent_of (i := i) a0 a1 b0.vd0 b1.vd0 hw
        (vd_mul0 b0.vd0 (vd_mono S.h0 (by exact_mod_cast hi.le))) (vd_mul0' b1.vd hw)
    · exact ent_of (i := j) a0 a1 b0.vd0 b1.vd0 hw
        (vd_mul0' b0.vd (vd_add vdeep_one hw))
        (vd_mul0 b1.vd0 (vd_mono S.w1 (by exact_mod_cast hj.le)))
    · exact ent_zero a0 a1 b0 b1 hw
  · rw [E.cl_mul v _ _ (unc_emb Q.M dα.nmq_ne) hx.ux, map_mul, map_pow, map_pow,
      E.cl_mul v _ _ (unc_pow uγ i) (unc_pow uδ j), cl_pow E v uγ, cl_pow E v uδ, cγ, cδ,
      pow_add, mul_comm]
  · rw [E.cl_mul v _ _ (unc_emb Q.M dβ.nmq_ne) hx.uy, map_mul, map_pow, map_pow,
      E.cl_mul v _ _ (unc_pow uγ' i) (unc_pow uδ j), cl_pow E v uγ', cl_pow E v uδ, cγ', cδ,
      mul_comm]

end Spl

/-- The corrected pairs at an auxiliary prime. -/
theorem exists_aux (Q : QM I w) (E : Eich I V k) (hv : v ∈ E.Aux) (G : GoodPl I v)
    (F : Cf f L w) (H : AR v E.e f) :
    ∃ x y, Pr Q.M v x y ∧ ∀ i i', i < E.e → i' < E.e → ∃ x' y', Pr Q.M v x' y' ∧
      E.cl v x' = E.cl v x * E.cn v (E.π v) ^ (i + i') ∧
      E.cl v y' = E.cl v y * (E.cn v (star (E.π v)) ^ i * E.cn v (E.π v) ^ i') := by
  obtain ⟨σ, hσ, hσ', h1, h2⟩ := exists_sigma E hv G
  obtain ⟨S, rfl⟩ := exists_spl F H hσ hσ'
  exact S.exists_corr Q E hv G h1 h2

end

end CubicSupply.Ob
end
