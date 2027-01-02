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

public import ThinPart.Shared.Gen.Act

@[expose] public section

set_option linter.all false

/-!
# Highest coefficients along a Galois action, and fixed translates into the big cell
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Gen

open Module Finset Matrix Function ThinPart LieArith LieArith.Cv LieArith.Cv.Rep
open LieArith.Cv.Coef (ψ0)

noncomputable section

/-! ### Polynomial functions of several variables -/

/-- Polynomial functions of several variables. -/
def mpl (F : Type) [Field F] (n : ℕ) : Subalgebra F ((Fin n → F) → F) :=
  (MvPolynomial.aeval (R := F) fun i : Fin n => fun c : Fin n → F => c i).range

theorem mpl_eval {F : Type} [Field F] {n : ℕ} (p : MvPolynomial (Fin n) F) (c : Fin n → F) :
    (MvPolynomial.aeval (R := F) (fun i : Fin n => fun c : Fin n → F => c i) p) c =
      MvPolynomial.eval c p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mpl_coord {F : Type} [Field F] {n : ℕ} (i : Fin n) : (fun c : Fin n → F => c i) ∈ mpl F n :=
  ⟨MvPolynomial.X i, by simp⟩

theorem mpl_eq_zero {F : Type} [Field F] [CharZero F] {n : ℕ} {f : (Fin n → F) → F}
    (hf : f ∈ mpl F n) (h : ∀ c : Fin n → ℕ, f (fun i => c i) = 0) (c : Fin n → F) : f c = 0 := by
  obtain ⟨p, rfl⟩ := hf
  have : p = 0 := MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → F))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x hx => by
      choose c hc using fun i => hx i trivial
      rw [show x = fun i => (c i : F) from funext fun i => (hc i).symm, ← mpl_eval, map_zero]
      exact h c
  simp [this]

variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F} {Q : Coef X F}
  {M : Submonoid (Mat X.n F)}

/-- The highest coefficients of a group element. -/
abbrev cf (Q : Coef X F) (g : Pr X F) (j : Fin X.S.r) : F := Q.f g.1 j

theorem cf_T (hQ : Coef.Ok P Q M) (z : Fin X.S.r → Fˣ) (j : Fin X.S.r) : cf Q (P.T z) j = z j :=
  congrFun (hQ.f_T' z) j

theorem cf_cell (hQ : Coef.Ok P Q M) {v w : Pr X F} (hv : v ∈ P.U (-μ0 X.S))
    (hw : w ∈ P.U (μ0 X.S)) (z : Fin X.S.r → Fˣ) (j : Fin X.S.r) :
    cf Q (v * P.T z * w) j = z j := by rw [cf, hQ.f_mul hv hw]; exact cf_T hQ z j

theorem T_ext (hQ : Coef.Ok P Q M) {z z' : Fin X.S.r → Fˣ} (h : P.T z = P.T z') : z = z' :=
  funext fun j => Units.ext (by rw [← cf_T hQ, h, cf_T hQ])

/-- On the group, the two minors defining the big cell agree. -/
theorem mnr0_eq (hS : Sgn X.S) {g : Pr X F} (hg : g ∈ P.G0) :
    mnr (ge (X.dl (μ0 X.S)) 0) (g.2 : Mat X.D F) = ψ0 X g.2 := by
  refine Coef.Ok.eq_of_cell (P := P) hS (f := fun g => mnr (ge (X.dl (μ0 X.S)) 0) (g.2 : Mat X.D F))
    (f' := fun g => ψ0 X g.2) (rgA_snd.mnr _) (rgA_snd.mnr _) ?_ hg
  rintro _ ⟨v, hv, z, w, hw, rfl⟩
  rw [ψ0_mul hv hw, Prod.snd_mul, Prod.snd_mul, Units.val_mul, Units.val_mul, mnr_U_right hw,
    mnr_U_left hv, ψ0, T_snd, RFr.coe_T, dg_eq, mnr_diagonal, mnr_diagonal]
  refine prod_congr rfl fun l _ => ?_
  obtain ⟨j | i, rfl⟩ := X.ix.surjective l
  · simp [RFr.tor, RSys.wt]
  · have := hS.rgl i
    simp only [ge_iff, X.dl_inr, show (0 ≤ dg X.S (μ0 X.S) i) = (1 ≤ dg X.S (μ0 X.S) i) from
      propext (by omega)]

/-- An element of the group with nonzero coefficients lies in the big cell. -/
theorem cell_of_cf (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {g : Pr X F} (hg : g ∈ P.G0)
    (h : ∀ j, cf Q g j ≠ 0) : P.Cell g := by
  refine hQ.cell_of_tst hS (G0_le_Nrm hg) (hQ.mem _ hg) (hQ.tst hS hg ?_)
  have : ψ0 X (g.2 : Mat X.D F) ≠ 0 := by
    rw [(hQ.idn hS hg).1]; exact pow_ne_zero _ (prod_ne_zero_iff.2 fun j _ => h j)
  rw [Dat.big, mnr0_eq hS hg]; exact mul_ne_zero this this

namespace Gal
variable {G : Gal P}

/-- Torus points commuting with the action. -/
def Eqv (G : Gal P) (z : Fin X.S.r → Fˣ) : Prop := ∀ j, (z (G.ps j) : F) = G.σ (z j)

theorem Eqv.it {z : Fin X.S.r → Fˣ} (h : G.Eqv z) (k : ℕ) (j : Fin X.S.r) :
    (z (G.ps^[k] j) : F) = G.σ^[k] (z j) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', h, ih]

theorem eqv_of (hQ : Coef.Ok P Q M) {z : Fin X.S.r → Fˣ} (h : P.T (G.tz z) = P.T z) : G.Eqv z :=
  fun j => by rw [← G.tz_ps, T_ext hQ h]

theorem Eqv.fix (hS : Sgn X.S) {z : Fin X.S.r → Fˣ} (h : G.Eqv z) : G.φ (P.T z) = P.T z := by
  rw [G.φ_T hS]; congr 1; ext l
  obtain ⟨j, rfl⟩ := G.ps.surjective l
  rw [G.tz_ps, h]

/-- A fixed product of an upper and a lower exponential with nonzero coefficients yields a
fixed torus point with the same coefficients. -/
theorem exists_T (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {x y : Vec X.D F} (hx : Pos x) (hy : Neg y)
    (hfx : G.f x = x) (hfy : G.f y = y) (h : ∀ j, cf Q (P.E x * P.E y) j ≠ 0) :
    ∃ z, G.Eqv z ∧ G.Wd 4 (P.T z) ∧ ∀ j, (z j : F) = cf Q (P.E x * P.E y) j := by
  have gx : G.Gen x := ⟨hfx, .inl hx⟩
  have gy : G.Gen y := ⟨hfy, .inr hy⟩
  have hc := cell_of_cf hQ hS (mul_mem (E_mem0' gx.2) (E_mem0' gy.2)) h
  obtain ⟨a, b, z, ga, ha, gb, hb, e, ez⟩ := G.cell_fix hS hc (by
    rw [G.mul _ (E_mem0' gx.2) _ (E_mem0' gy.2), gx.fix, gy.fix])
  refine ⟨z, eqv_of hQ ez, ?_, fun j => by rw [e, cf_cell hQ (E_mem_U ha) (E_mem_U hb)]⟩
  rw [show P.T z = (P.E a)⁻¹ * (P.E x * P.E y) * (P.E b)⁻¹ by rw [e]; group]
  exact (ga.wd_inv.mul (gx.wd.mul gy.wd)).mul gb.wd_inv

/-! ### Fixed translates into the big cell -/

/-- The fixed vectors span the positive unipotent algebra. -/
theorem Cyc.span {n : ℕ} (h : G.Cyc n) {x : Vec X.D F} (hx : Pos x) :
    x ∈ Submodule.span F {w | G.f w = w ∧ Pos w} := by
  refine ind_up (P := P) hx (zero_mem _) (fun _ _ => add_mem) (fun r _ => Submodule.smul_mem _ r)
    fun i hi => ?_
  obtain ⟨v, ⟨s, hs, rfl⟩, hv⟩ := h.fix i
  refine (Submodule.smul_mem_iff _ hs).1 ?_
  by_contra hn
  obtain ⟨lam, h0, hle⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨w, hw, hw0, hU⟩ := h.ord.exists_trc G.f G.tr.smul hv lam h0
  exact hw0 (hle (Submodule.subset_span ⟨hw, hU (upS _ 1) fun l _ =>
    G.pos_it l ((pos_e (dg_μ0_pos.1 hi)).smul s)⟩))

/-- Every fixed point of the group enters the big cell after translation by the exponential of
a fixed positive vector. -/
theorem Cyc.exists_cell {n : ℕ} (h : G.Cyc n) (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {g : Pr X F}
    (hg : g ∈ P.G0) : ∃ x, G.Gen x ∧ P.Cell (P.E x * g) := by
  obtain ⟨_, ⟨x0, hx0, rfl⟩, hb⟩ := exists_big hS (g := g) (inv_mem hg) (by
    rw [inv_mul_cancel]; exact big_one.trans_ne one_ne_zero)
  obtain ⟨k, c0, v, hv⟩ := Submodule.mem_span_set'.1 (h.span hx0)
  let γ : (Fin k → F) → Vec X.D F := fun c => ∑ i, c i • (v i : Vec X.D F)
  have hγ : ∀ c, Pos (γ c) := fun c =>
    (upS (X.dl (μ0 X.S)) 1).sum_mem fun i _ => Submodule.smul_mem _ _ (v i).2.2
  have hlin : ∀ {m : ℕ} (L : Vec X.D F →ₗ[F] Mat m F), InA (mpl F k) fun c => L (γ c) :=
    fun L => by
      simp only [γ, map_sum, map_smul]
      exact InA.sum _ fun i _ => (InA.const _).smul (mpl_coord i)
  have hpl := rgA_comp (γ := fun c => P.E (γ c)) (B := mpl F k)
    (by simp only [fun c => coe_E_fst (P.nil_of_upV (hγ c))]; exact (hlin P.τ).exp)
    (by simp only [fun c => coe_E_snd (P.nil_of_upV (hγ c))]; exact (hlin (adL P.c)).exp)
    (rgA_mul (rgA_big (X := X) (F := F) (μ0 X.S)) 1 g)
  by_contra! H
  refine hb ?_
  have := mpl_eq_zero hpl (fun c => ?_) c0
  · simpa [γ, hv] using this
  by_contra hne
  have hfix : G.Gen (γ fun i => c i) := ⟨by
    simp only [γ, map_sum, G.tr.smul, map_natCast]
    exact sum_congr rfl fun i _ => by rw [(v i).2.1], .inl (hγ _)⟩
  have hm := mul_mem (E_mem0' hfix.2) hg
  exact H _ hfix (hQ.cell_of_tst hS (G0_le_Nrm hm) (hQ.mem _ hm) (hQ.tst hS hm (by simpa using hne)))

end Gal

end

end Shared.Gen
