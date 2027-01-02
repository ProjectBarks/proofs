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

public import ThinPart.LevelTheory.TorGeom
public import ThinPart.LieArith.Elem
public import ThinPart.Shared.Tor.Vol

@[expose] public section

set_option linter.all false

/-!
# The covolume bound in dimension `D > 3`

The torus count supplies many separated pairs for the anisotropic centralizer of a short
regular element. Their realizations in `G` have bounded overlap modulo `Δ`, so the covolume
of `Δ` is at least `|disc k|^(1/4)` up to a factor `exp (C (R + d))`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.TG

open Module Finset Matrix Real NumberField ThinPart Shared Shared.Tor Shared.Torus
open LieArith (GTor RSys monoM Elem)

noncomputable section

variable {A : Amb} {P : Arith A}

/-! ### Translation between the datum and the root system -/

section Trans
variable {r : Rat P} {n : ℕ} {E : ℝ} (X : Elem r n E)

/-- A divisor in the coordinates of the coweights. -/
def dv (δ : Div X.L X.T.m) : Div X.L X.S.r := fun w j => δ w (X.e.symm (X.S.s j))

/-- A log vector in the coordinates of the roots. -/
def lv (u : LogVec X.L X.T.m) : LogVec X.L X.S.m := fun τ i => u τ (X.e.symm i)

theorem ev_dv {δ : Div X.L X.T.m} {w : Pm X.L} {y : Fin X.S.r → ℤ}
    (h : δ w = X.S.ev y ∘ X.e) : dv X δ w = y := funext fun j => by simp [dv, h]

theorem aniso : Aniso X.G := fun w hw => by
  have h := X.valid.aniso _ ((X.mem _).2 ⟨w, rfl⟩) fun g => funext fun i => by
    obtain ⟨i, rfl⟩ := (X.T.π g).surjective i
    simp only [Datum.act, Equiv.symm_apply_apply, Function.comp_apply, X.π_eq]
    rw [← (X.G.isAut g).ev_act w, hw]
  exact funext fun j => by simpa using congrFun h (X.e.symm (X.S.s j))

theorem pt_of {x : Fin X.T.m → X.Lˣ} (h : X.T.IsPt x) :
    ∃ z, X.G.Rat' z ∧ ∀ i, x i = monoM X.S.A z (X.e i) :=
  let ⟨z, a, ha, hx⟩ := (X.isPt x).1 h; ⟨z, (X.G.exists_down_iff z).1 ⟨a, ha⟩, hx⟩

theorem dv_divOf {x : Fin X.T.m → X.Lˣ} {z : Fin X.S.r → X.Lˣ}
    (hx : ∀ i, x i = monoM X.S.A z (X.e i)) : dv X (divOf x) = dvOf z := by
  ext w j
  have : monoM X.S.A z (X.S.s j) = z j := congrFun (X.S.comp_monoM z) j
  simp only [dv, divOf, hx, Equiv.apply_symm_apply, this]; rfl

theorem okDiv {B : Finset (Pm X.L)} {δ : Div X.L X.T.m} (h : X.T.DivOK B δ) :
    OkDiv X.G B (dv X δ) := by
  obtain ⟨h1, h2, j, x, hj, hx, hd⟩ := h
  obtain ⟨z, hz, hxz⟩ := pt_of X hx
  refine ⟨fun w => ?_, fun w hw => h2 w fun h0 => hw (funext fun l => ?_), j, z, hj, hz, ?_⟩
  · obtain ⟨y, hy, e⟩ := X.mem₁ _ (h1 w); rwa [ev_dv X e]
  · simp [dv, h0]
  · rw [← dv_divOf X hxz, hd]; rfl

theorem lv_mem {u : LogVec X.L X.T.m} (h : u ∈ X.T.logSpace) : lv X u ∈ logSp X.G := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨z, hz, hxz⟩ := pt_of X hx
    exact Submodule.subset_span ⟨z, hz, by ext τ i; simp [lv, lg, logOf, hxz]⟩
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul c _ _ h => exact Submodule.smul_mem _ c h

theorem near_of {B : Finset (Pm X.L)} {s : ℝ} {δ δ' : Div X.L X.T.m}
    {u u' : LogVec X.L X.T.m} (hδ : X.T.DivOK B δ) (hδ' : X.T.DivOK B δ')
    (h : NearG X.G s (dv X δ) (lv X u) (dv X δ') (lv X u')) : X.T.Near s δ u δ' u' := by
  obtain ⟨z, hz, hd, hl⟩ := h
  obtain ⟨a, ha⟩ := (X.G.exists_down_iff z).2 hz
  refine ⟨fun i => monoM X.S.A z (X.e i), (X.isPt _).2 ⟨z, a, ha, fun _ => rfl⟩, ?_,
    fun τ i => by simpa [lv, lg, logOf] using hl τ (X.e i)⟩
  ext w i
  obtain ⟨y, -, e⟩ := X.mem₁ _ (hδ.1 w)
  obtain ⟨y', -, e'⟩ := X.mem₁ _ (hδ'.1 w)
  have h1 : dvOf z w = y - y' := by
    rw [hd, Pi.sub_apply, ev_dv X e, ev_dv X e']
  change ou w (LieArith.mono z (X.S.A (X.e i))) = δ w i - δ' w i
  rw [← ev_dvOf, h1, e, e']
  simp [RSys.ev_int, mulVec_sub]

end Trans

/-! ### Numerics -/

theorem num {C C₀ C₂ ρ D N v J V d R : ℝ} {c rk q : ℕ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hρ : 0 < ρ) (hρE : log ρ ≤ C₀ * (R + d)) (hD : 1 ≤ D) (hq : q < rk)
    (hd : 1 ≤ d) (hR : 0 ≤ R) (hv : 0 < v) (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (h₁ : exp (-C * d) * ρ ^ (-C) * D ^ (((rk : ℝ) - q) / 2 - 1 / 4) ≤ N * (1 + 4) ^ c)
    (h₂ : J * N * v ≤ exp (C₂ * (R + d)) * V) :
    J * D ^ (1 / 4 : ℝ) ≤ exp ((C + C * C₀ + C₂ + (1 + 4) ^ c / v) * (R + d)) * V := by
  set K : ℝ := (1 + 4) ^ c
  have h3 : exp (-(C * C₀ * (R + d))) ≤ ρ ^ (-C) := by
    rw [rpow_def_of_pos hρ, exp_le_exp]
    have := mul_le_mul_of_nonneg_left hρE hC
    linarith
  have h4 : D ^ (1 / 4 : ℝ) ≤ D ^ (((rk : ℝ) - q) / 2 - 1 / 4) := by
    refine rpow_le_rpow_of_exponent_le hD ?_
    have : (q : ℝ) + 1 ≤ rk := by exact_mod_cast hq
    linarith
  have h5 : exp (-(C * (R + d))) ≤ exp (-C * d) := exp_le_exp.2 (by nlinarith)
  have h6 : exp (-((C + C * C₀) * (R + d))) * D ^ (1 / 4 : ℝ) ≤ N * K := by
    rw [show -((C + C * C₀) * (R + d)) = -(C * (R + d)) + -(C * C₀ * (R + d)) by ring, exp_add]
    exact (mul_le_mul (mul_le_mul h5 h3 (exp_pos _).le (exp_pos _).le) h4
      (rpow_nonneg (by linarith) _) (by positivity)).trans h₁
  have h7 : K / v ≤ exp (K / v * (R + d)) := by
    have : 0 ≤ K / v := by positivity
    exact (le_trans (by linarith) (add_one_le_exp (K / v))).trans
      (exp_le_exp.2 (le_mul_of_one_le_right this (by linarith)))
  have h8 : J * D ^ (1 / 4 : ℝ) ≤
      exp ((C + C * C₀) * (R + d)) * (K / v) * (exp (C₂ * (R + d)) * V) := by
    calc J * D ^ (1 / 4 : ℝ)
        = exp ((C + C * C₀) * (R + d)) * J *
            (exp (-((C + C * C₀) * (R + d))) * D ^ (1 / 4 : ℝ)) := by
          rw [Real.exp_neg]; field_simp
      _ ≤ exp ((C + C * C₀) * (R + d)) * J * (N * K) := by gcongr
      _ = exp ((C + C * C₀) * (R + d)) * (K / v) * (J * N * v) := by field_simp
      _ ≤ _ := by gcongr
  refine h8.trans ?_
  rw [show (C + C * C₀ + C₂ + K / v) * (R + d) =
    (C + C * C₀) * (R + d) + K / v * (R + d) + C₂ * (R + d) by ring, exp_add, exp_add,
    mul_assoc (exp _ * exp _)]
  gcongr

end

end LevelTheory.TG

namespace LevelTheory

open Module Real NumberField Shared Shared.Tor LevelTheory.TG

/-- The covolume bound in dimension `D > 3`. -/
theorem base (A : Shared.Amb) (hT : Shared.TorusC) (hR : Shared.Tor.RealC A) :
    Shared.BaseR A fun D => 3 < D := by
  obtain ⟨T, n, C₀, hC₀, hX⟩ := LieArith.elemC A
  obtain ⟨C, c, hC, hcount⟩ := hT n (1 / 4) (by norm_num)
  obtain ⟨C₂, hC₂, hgeom⟩ := exists_geom A n hR
  obtain ⟨v, hv, hvol⟩ := exists_le_vol A
  refine ⟨T, C + C * C₀ + C₂ + (1 + 4) ^ c / v, 1 / 4, by positivity, by norm_num, ?_⟩
  rintro P r - R x hR0 ⟨hseen, s, hs, hxs⟩
  obtain ⟨X, i, hi⟩ := hX P r s R hR0 hs ⟨x, hxs, hseen⟩
  obtain ⟨B, hB⟩ := hgeom P r X.γ X.L X.G (by have := X.two_le; omega) (aniso X) X.valid.deg_le
  obtain ⟨N, δ, u, hok, hsep, hN⟩ := hcount P.k X.L X.T X.valid B 4 (by norm_num)
  obtain ⟨y, hy⟩ := hB R x hR0 (hi ▸ hxs i) (Fin N) (fun a => dv X (δ a)) (fun a => lv X (u a))
    (fun a => ⟨okDiv X (hok a).1, lv_mem X (hok a).2⟩)
    fun a b h => by_contra fun hab => hsep a b hab (near_of X (hok a).1 (hok b).1 h)
  have hV := hvol P r (Fin N) y _ (LieArith.idx_ne_zero r) (exp_pos _).le hy
  rw [Fintype.card_fin] at hV
  have hL : (0 : ℝ) < |(discr X.L : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero X.L)
  have hk : (0 : ℝ) < |(discr P.k : ℝ)| := one_pos.trans_le P.one_le_dsc
  exact ⟨LieArith.idx_ne_zero r, num hC hC₀ (by positivity) X.disc P.one_le_dsc X.q_lt
    P.one_le_deg hR0 hv (Nat.cast_nonneg _) ENNReal.toReal_nonneg hN hV⟩

end LevelTheory
