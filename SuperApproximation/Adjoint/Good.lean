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

public import SuperApproximation.Adjoint.Comp

/-!
# Uniform losses on the components
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open Shared (QMat QVec PMat toP IntM IntV LieModel pexp plog)
open scoped NumberField

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

section Aux
variable {p D : ℕ} [hp : Fact p.Prime] {i j k : ℤ} {x y z : PMat p D}

theorem dp_sc' (h : Dp j x) (hk : k ≤ i + j) : Dp k (sc i x) := (dp_sc.2 h).mono hk
theorem dp_of_sc (h : Dp k (sc i x)) (hj : i + j ≤ k) : Dp j x := dp_sc.1 (h.mono hj)
theorem mul_sc (i : ℤ) (x y : PMat p D) : x * sc i y = sc i (x * y) := mul_smul_comm _ _ _
theorem sc_mul (i : ℤ) (x y : PMat p D) : sc i x * y = sc i (x * y) := smul_mul_assoc _ _ _
theorem sc_congr (h : i = j) (x : PMat p D) : sc i x = sc j x := h ▸ rfl

theorem exists_shallow {ι : Type*} {s : Finset ι} {f : ι → PMat p D}
    (h : ¬ Dp i (∑ a ∈ s, f a)) : ∃ a ∈ s, ¬ Dp i (f a) := by
  by_contra hc; push Not at hc; exact h (Dp.sum hc)

theorem ne_zero_of_not_dp (h : ¬ Dp i x) : x ≠ 0 := fun e => h (e ▸ Dp.zero i)

/-- The valuation of a family, capped. -/
theorem exists_cap (P : ℤ → Prop) (hP : ∀ a b, a ≤ b → P b → P a) {a : ℤ} (ha : P a) (n : ℕ) :
    ∃ v : ℤ, a ≤ v ∧ v ≤ a + n ∧ P v ∧ (v < a + n → ¬ P (v + 1)) := by
  classical
  induction n with
  | zero => exact ⟨a, le_rfl, by simp, ha, by simp⟩
  | succ n ih =>
    obtain ⟨v, h1, h2, h3, h4⟩ := ih
    by_cases hv : v < a + n
    · exact ⟨v, h1, by omega, h3, fun _ => h4 hv⟩
    · by_cases hm : P (v + 1)
      · exact ⟨v + 1, by omega, by omega, hm, fun _ => by omega⟩
      · exact ⟨v, h1, by omega, h3, fun _ => hm⟩

theorem exists_dp_cap (h : Dp i x) (hx : ¬ Dp j x) : ∃ v, i ≤ v ∧ v < j ∧ Dp v x ∧ ¬ Dp (v + 1) x := by
  have hij : i < j := not_le.1 fun h' => hx (h.mono h')
  obtain ⟨v, h1, h2, h3, h4⟩ := exists_cap (fun v => Dp v x) (fun a b hab hb => hb.mono hab) h
    (j - i).toNat
  have hv : v < j := not_le.1 fun h' => hx (h3.mono h')
  exact ⟨v, h1, hv, h3, h4 (by omega)⟩

end Aux

variable {p : ℕ} [hp : Fact p.Prime] {𝔤 : LieModel}

theorem apq_sc (i : ℤ) (y X : PMat p 𝔤.D) : apq p 𝔤 (sc i y) X = sc i (apq p 𝔤 y X) := apq_smul ..
theorem apq_sc' (i : ℤ) (y X : PMat p 𝔤.D) : apq p 𝔤 y (sc i X) = sc i (apq p 𝔤 y X) := apq_smul' ..
theorem sc_mem_sub {W : Submodule ℚ_[p] (PMat p 𝔤.D)} {x : PMat p 𝔤.D} (h : x ∈ W) (i : ℤ) :
    sc i x ∈ W := Submodule.smul_mem _ _ h

namespace Comp
variable {κ : Comp p 𝔤} {i j k : ℤ} {X Y z w : PMat p 𝔤.D}

theorem V_Vq (h : X ∈ κ.V) : X ∈ Vq p 𝔤 := (mem_V.1 h).1
theorem e_fix (h : X ∈ κ.V) : κ.e * X = X := (mem_V.1 h).2
theorem F_V (h : X ∈ κ.lat.F i) : X ∈ κ.V := (mem_F.1 h).1
theorem F_Vq (h : X ∈ κ.lat.F i) : X ∈ Vq p 𝔤 := V_Vq (F_V h)
theorem F_dp (h : X ∈ κ.lat.F i) : Dp i X := (mem_F.1 h).2
theorem mk_F (h : X ∈ κ.V) (h' : Dp j X) (hij : i ≤ j) : X ∈ κ.lat.F i := mem_F.2 ⟨h, h'.mono hij⟩
theorem not_dp_of_not_F (h : X ∈ κ.V) (h' : X ∉ κ.lat.F i) : ¬ Dp i X := fun h2 => h' (mem_F.2 ⟨h, h2⟩)

theorem Loc.comm (hz : κ.Loc z) (hX : X ∈ Vq p 𝔤) : X * z = z * X := Env_comm (Vq_le_Env hX) hz.1
theorem Loc.sc (hz : κ.Loc z) (i : ℤ) : κ.Loc (sc i z) := hz.smul _
theorem Loc.sum {ι : Type*} (s : Finset ι) (f : ι → PMat p 𝔤.D) (h : ∀ a ∈ s, κ.Loc (f a)) :
    κ.Loc (∑ a ∈ s, f a) := sum_induction f κ.Loc (fun _ _ => Loc.add) Loc.zero h
theorem Loc.comm' (hz : κ.Loc z) (hw : κ.Loc w) : z * w = w * z := Zq_comm hz.1 hw.1
theorem Loc.fix' (hz : κ.Loc z) : z * κ.e = z := hz.mul_e.trans hz.2
theorem Loc.env (hz : κ.Loc z) : z ∈ Env p 𝔤 := Zq_le_Env _ hz.1
theorem Loc.apq (hz : κ.Loc z) (hX : X ∈ Vq p 𝔤) : apq p 𝔤 z X = z * X := apq_eq_mul hz.1 hX
theorem Loc.act (hz : κ.Loc z) (hX : X ∈ Vq p 𝔤) : z * X ∈ κ.V := κ.loc_act hz hX
theorem Loc.mul_F (hz : κ.Loc z) (hd : Dp i z) (hX : X ∈ κ.lat.F j) (hk : k ≤ i + j) :
    z * X ∈ κ.lat.F k := mk_F (hz.act (F_Vq hX)) (hd.mul (F_dp hX)) hk

theorem br_loc_left (hz : κ.Loc z) (hY : Y ∈ Vq p 𝔤) : br (z * X) Y = z * br X Y :=
  br_mul_left (hz.comm hY)
theorem br_loc_right (hz : κ.Loc z) (hX : X ∈ Vq p 𝔤) : br X (z * Y) = z * br X Y :=
  br_mul_right (hz.comm hX)
theorem e_br (hY : Y ∈ Vq p 𝔤) : κ.e * br X Y = br (κ.e * X) Y := (br_loc_left κ.loc_e hY).symm
theorem e_br' (hX : X ∈ Vq p 𝔤) : κ.e * br X Y = br X (κ.e * Y) := (br_loc_right κ.loc_e hX).symm

theorem cf_e (hX : X ∈ Vq p 𝔤) (a : Fin κ.F.n) : κ.cf a (κ.e * X) = κ.cf a X :=
  (κ.cf_mul κ.e_mem hX a).trans (κ.loc_cf a X).2
theorem cf_loc (hz : κ.Loc z) (hX : X ∈ Vq p 𝔤) (a : Fin κ.F.n) : κ.cf a (z * X) = z * κ.cf a X :=
  κ.cf_mul hz.1 hX a
theorem cf_sc (a : Fin κ.F.n) (i : ℤ) (X : PMat p 𝔤.D) : κ.cf a (sc i X) = sc i (κ.cf a X) :=
  κ.cf_smul ..

/-- `y` is an operator supported on the component. -/
def Op (κ : Comp p 𝔤) (y : PMat p 𝔤.D) : Prop := y ∈ Env p 𝔤 ∧ κ.e * y = y

theorem op_mul {y : PMat p 𝔤.D} (hy : y ∈ Env p 𝔤) : κ.Op (κ.e * y) :=
  ⟨Env_mul κ.e_env hy, by rw [← mul_assoc, e_mul_e]⟩
theorem op_u (a c : Fin κ.F.n) : κ.Op (κ.u a c) := op_mul (tp_mem_Env (κ.F.u_mem a c))
theorem Loc.op (hz : κ.Loc z) : κ.Op z := ⟨hz.env, hz.2⟩
theorem Op.mul {y : PMat p 𝔤.D} (hz : κ.Op z) (hy : y ∈ Env p 𝔤) : κ.Op (z * y) :=
  ⟨Env_mul hz.1 hy, by rw [← mul_assoc, hz.2]⟩
theorem Op.sum {ι : Type*} (s : Finset ι) (f : ι → PMat p 𝔤.D) (h : ∀ a ∈ s, κ.Op (f a)) :
    κ.Op (∑ a ∈ s, f a) :=
  sum_induction f κ.Op (fun _ _ ha hb => ⟨add_mem ha.1 hb.1, by rw [mul_add, ha.2, hb.2]⟩)
    ⟨zero_mem _, mul_zero _⟩ h
theorem Op.sc (hz : κ.Op z) (i : ℤ) : κ.Op (sc i z) := ⟨sc_mem_sub hz.1 i, by rw [mul_sc, hz.2]⟩
theorem Op.apq_V (hz : κ.Op z) (X : PMat p 𝔤.D) : apq p 𝔤 z X ∈ κ.V := by
  rw [← hz.2, apq_mul, apq_e (apq_mem _ _)]; exact κ.proj_mem (apq_mem _ _)
theorem Op.apq_loc (hy : κ.Op Y) (hz : κ.Loc z) (hX : X ∈ Vq p 𝔤) :
    apq p 𝔤 Y (z * X) = z * apq p 𝔤 Y X := by
  rw [← hz.apq hX, ← hz.apq (apq_mem _ _), ← apq_mul, ← apq_mul, Env_comm hy.1 hz.1]

/-- The operator `∑ a c, s a c * u a c`. -/
def opOf (κ : Comp p 𝔤) (s : Fin κ.F.n → Fin κ.F.n → PMat p 𝔤.D) : PMat p 𝔤.D :=
  ∑ a, ∑ c, s a c * κ.u a c

theorem op_opOf {s : Fin κ.F.n → Fin κ.F.n → PMat p 𝔤.D} (hs : ∀ a c, κ.Loc (s a c)) :
    κ.Op (κ.opOf s) :=
  Op.sum _ _ fun a _ => Op.sum _ _ fun c _ => (hs a c).op.mul (κ.u_env a c)

theorem apq_opOf {s : Fin κ.F.n → Fin κ.F.n → PMat p 𝔤.D} (hs : ∀ a c, κ.Loc (s a c))
    (X : PMat p 𝔤.D) : apq p 𝔤 (κ.opOf s) X = ∑ a, ∑ c, s a c * (κ.cf c X * κ.b a) := by
  simp only [opOf, apq_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  rw [apq_mul, (hs a c).apq (apq_mem _ _), κ.apq_u]

theorem not_dp_e : ¬ Dp 1 κ.e := fun h => κ.e_ne (Dp.eq_zero fun n => by
  have : ∀ n : ℕ, Dp n κ.e := fun n => by
    induction n with
    | zero => exact h.mono (by omega)
    | succ n ih => rw [← κ.e_mul_e]; exact ih.mul' h (by omega)
  exact this n)

theorem b_ne (a : Fin κ.F.n) : κ.b a ≠ 0 := fun h => κ.e_ne (by
  have := κ.cf_b a a
  rw [ite_eq_left rfl, h] at this
  rw [← this]; simp [cf])

end Comp

/-! ### Raw bounds -/

open Calculus.Ad.Comp

/-- Raw bounds at one prime. -/
structure Raw (𝔤 : LieModel) (c : ℕ) (p : ℕ) [Fact p.Prime] : Prop where
  bd : ∀ i, (kemb (𝔤 := 𝔤) i).Bd (p := p) c
  un : ∀ (i : ℤ) X, Dp i X → Dv (i - c) (unq p 𝔤 X)
  db : ∀ i a, Dp (-c) (tp p (𝔤.ad ((frame i).b a)))
  du : ∀ i a c', Dp (-c) (tp p ((frame (𝔤 := 𝔤) i).u a c'))
  dcf : ∀ i a (j : ℤ) (x : PVec p 𝔤.D), Dv j x → Dp (j - c) ((frame (𝔤 := 𝔤) i).cfq a x)

theorem unif_raw (𝔤 : LieModel) : Unif fun c p _ => Raw 𝔤 c p := by
  have h1 := Unif.all fun i => (kemb (𝔤 := 𝔤) i).unif_bd
  have h2 := unif_MV (un 𝔤)
  have h3 := Unif.all fun i => Unif.all fun a => unif_mat (𝔤.ad ((frame i).b a))
  have h4 := Unif.all fun i => Unif.all fun a => Unif.all fun c => unif_mat ((frame (𝔤 := 𝔤) i).u a c)
  have h5 := Unif.all fun i => Unif.all fun a => unif_VM ((frame (𝔤 := 𝔤) i).cf a)
  exact (h1.and (h2.and (h3.and (h4.and h5)))).imp fun c p _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

namespace Raw
variable {c : ℕ} (h : Raw 𝔤 c p) (κ : Comp p 𝔤) {i j : ℤ} {X Y z : PMat p 𝔤.D}
include h

theorem e : Dp (-c) κ.e := (h.bd κ.i).dp_ι (by rw [sn_one])
theorem b (a : Fin κ.F.n) : Dp (-c - c) (κ.b a) := by
  rw [Comp.b, adq_vp]; exact (h.e κ).mul' (h.db κ.i a) (by omega)
theorem u (a a' : Fin κ.F.n) : Dp (-c - c) (κ.u a a') := (h.e κ).mul' (h.du κ.i a a') (by omega)
theorem cf (a : Fin κ.F.n) (hX : Dp i X) : Dp (i - c - c - c) (κ.cf a X) :=
  (h.e κ).mul' (h.dcf κ.i a _ _ (h.un _ _ hX)) (by omega)
theorem act {y : PMat p 𝔤.D} (hy : Dp i y) (hX : Dp j X) : Dp (i + j - c) (apq p 𝔤 y X) :=
  (dp_adq (Dv.mulVec' hy (h.un _ _ hX))).mono (by omega)

theorem inv (hz : κ.Loc z) (hi : ¬ Dp (i + 1) z) :
    ∃ w, κ.Loc w ∧ z * w = κ.e ∧ Dp (-i - 1 - c - c) w := by
  obtain ⟨x, rfl⟩ := κ.exists_loc hz
  exact ⟨_, κ.loc_ι x⁻¹, by rw [← KEmb.ι_mul, mul_inv_cancel₀ (by
    rintro rfl; rw [map_zero] at hi; exact hi (Dp.zero _))]; rfl, (h.bd κ.i).dp_inv hi⟩

/-- Coefficients of an operator moving `X` to `Y`. -/
theorem exists_move (hX : X ∈ κ.lat.F i) (hX' : X ∉ κ.lat.F (i + 1)) (hY : Y ∈ κ.lat.F j) :
    ∃ s : Fin κ.F.n → Fin κ.F.n → PMat p 𝔤.D, (∀ a c, κ.Loc (s a c)) ∧
      (∀ a c', Dp (j - i - 8 * c - 1) (s a c')) ∧
      ∑ a, ∑ c', s a c' * (κ.cf c' X * κ.b a) = Y := by
  obtain ⟨c₀, hc₀⟩ : ∃ a, ¬ Dp (i + 1 + c + c) (κ.cf a X) := by
    by_contra hd; push Not at hd
    exact not_dp_of_not_F (F_V hX) hX' (by
      rw [← κ.recon (F_V hX)]
      exact Dp.sum fun a ha => Dp.mul' (hd a) (h.b κ a) (by omega))
  obtain ⟨w, hw, hxw, hwd⟩ := h.inv κ (κ.loc_cf c₀ X) (i := i + c + c) (by rwa [show i + c + c + 1 = i + 1 + c + c by ring])
  refine ⟨fun a c' => if c' = c₀ then κ.cf a Y * w else 0, fun a c' => ?_, fun a c' => ?_, ?_⟩
  · dsimp only; split_ifs
    exacts [(κ.loc_cf a Y).mul hw, Loc.zero]
  · dsimp only; split_ifs
    exacts [(h.cf κ a (F_dp hY)).mul' hwd (by omega), Dp.zero _]
  · conv_rhs => rw [← κ.recon (F_V hY)]
    refine sum_congr rfl fun a _ => ?_
    dsimp only
    rw [sum_eq_single c₀ (fun c' _ hc => by simp [hc]) (by simp), ite_eq_left rfl, mul_assoc,
      ← mul_assoc w, hw.comm' (κ.loc_cf c₀ X), hxw, e_fix (κ.b_mem a)]

end Raw

end

end Calculus.Ad
