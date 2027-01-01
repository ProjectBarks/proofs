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
public import DegreeSixKernel.LatticeDecay.Ei.Sc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The filtration of the norm one group and spanning by conjugates. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open LatticeDecay.Ei.BN Module NumberField
open scoped Quaternion

noncomputable section
variable {F A : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [IsCub F A]
  {m : ℕ} {Q : Bd F A m}

/-- A fixed family of conjugations. -/
structure Fam (F A : Type) [Field F] [NumberField F] [DivisionRing A] [Algebra F A]
    [IsCub F A] where
  C : Finset A
  d : ℕ
  hd : d ≠ 0
  hc : ∀ c ∈ C, c ≠ 0
  hz : ∀ (a : Fin 9 → 𝓞 F) (j : Fin 9), ∃ z : C → ℤ, ∀ x : A,
    ∑ c : C, z c • cj (k := F) c.1 x =
      (d : F) • (∑ i, (a i : F) * (ob F A).repr (prA F x) i) • prA F (ob F A j)

theorem nonempty_fam : Nonempty (Fam F A) :=
  let ⟨C, d, hd, hc, hz⟩ := exists_family F A; ⟨⟨C, d, hd, hc, hz⟩⟩

/-- `∑ i, a i (prA x)_i`. -/
def wt (a : Fin 9 → 𝓞 F) (x : A) : F := ∑ i, (a i : F) * co F i (prA F x)

/-- The family loses at most `b` above `m`. -/
structure Fam.Ok (Φ : Fam F A) (m b : ℕ) : Prop where
  cj : ∀ c ∈ Φ.C, ∀ x, Co F m 0 x → Bc F m b (cj (k := F) c x)
  d : Bn m b ((Φ.d : F)⁻¹)

theorem Fam.exists_ok (Φ : Fam F A) (hm : m ≠ 0) : Ev fun b ↦ Φ.Ok m b :=
  ((Ev.all fun c : Φ.C ↦ ev_end hm (cj (k := F) c.1)).and (ev_sm hm (Φ.d : F)⁻¹)).imp
    fun _ h ↦ ⟨fun c hc ↦ h.1 ⟨c, hc⟩, h.2⟩

theorem Bd.mono' (Q : Bd F A m) {b : ℕ} (h : Q.b ≤ b) : ∃ Q' : Bd F A m, Q'.b = b :=
  ⟨⟨Q.hm, b, fun x y hx hy ↦ (Q.mul x y hx hy).bd_mono h, Q.one.bd_mono h,
    fun x hx ↦ BN.bd_mono (Q.trb x hx) h, fun x hx ↦ (Q.prb x hx).bd_mono h,
    BN.bd_mono Q.six h⟩, rfl⟩

theorem Fam.exists_bd (Φ : Fam F A) (hm : m ≠ 0) : ∃ Q : Bd F A m, Φ.Ok m Q.b := by
  obtain ⟨Q⟩ := nonempty_bd (F := F) (A := A) hm
  obtain ⟨b, hb⟩ := Φ.exists_ok hm
  obtain ⟨Q', e⟩ := Q.mono' (le_max_left Q.b b)
  exact ⟨Q', e ▸ hb _ (le_max_right _ _)⟩

namespace Sc
variable (S : Sc Q)

section Grp
variable {G : Type} [Group G] (f : G →* A) (hf : ∀ g, nr F (f g) = 1)

include hf in
theorem nr_f (g : G) : nr F (f g - 1 + 1) = 1 := by rw [sub_add_cancel, hf]

theorem f_inv (g : G) : f g⁻¹ = (f g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])

theorem f_mul_sub (g h : G) : f (g * h) - 1 - (f g - 1 + (f h - 1)) = (f g - 1) * (f h - 1) := by
  rw [map_mul]; noncomm_ring

/-- Elements congruent to `1` modulo `L t`. -/
def grp (t : ℕ) : Subgroup G where
  carrier := {g | f g - 1 ∈ S.L t}
  one_mem' := by change f 1 - 1 ∈ S.L t; rw [map_one, sub_self]; exact zero_mem _
  mul_mem' {g h} hg hh := by
    change f (g * h) - 1 ∈ S.L t
    rw [← sub_add_cancel (f (g * h) - 1) (f g - 1 + (f h - 1)), f_mul_sub]
    exact add_mem (S.mul_mem_L hg hh) (add_mem hg hh)
  inv_mem' {g} hg := by
    change f g⁻¹ - 1 ∈ S.L t
    have := S.inv_mem_L hg (nr_f f hf g)
    rwa [sub_add_cancel, ← f_inv] at this

/-- The filtration. -/
def filt : Filt G A where
  m := Q.M
  r0 := 0
  κ := 1
  F := S.grp f hf
  L := S.L
  vec g := f g - 1
  π := ((3 : F)⁻¹ • (prLA F : Module.End F A)).toAddMonoidHom
  F_anti _ _ h _ hg := S.anti h hg
  L_anti := S.anti
  smul_mem _ y hy := by rw [nsmul_eqA (F := F)]; exact S.succ_mem_iff.2 hy
  div t y hy := ⟨(Q.M : F)⁻¹ • y, S.succ_mem_iff.1 (by rwa [smul_inv_smul₀ Q.M_ne']), by
    rw [nsmul_eqA (F := F), smul_inv_smul₀ Q.M_ne']⟩
  vec_mem _ _ _ h := h
  mem_F _ _ _ h := h
  vec_one := by rw [map_one, sub_self]
  vec_π _ _ g _ hs h := S.pj_mem hs h (nr_f f hf g)
  vec_mul _ _ g h _ hs hg hh := by rw [f_mul_sub]; exact S.mul_mem_sq hs hg hh

end Grp

variable {Φ : Fam F A}

theorem cj_mem (hΦ : Φ.Ok m Q.b) {t : ℕ} {x : A} (hx : x ∈ S.L (t + 1)) (c : Φ.C) :
    cj (k := F) c.1 x ∈ S.L t := by
  obtain ⟨w, hw, rfl⟩ := S.elim hx
  rw [map_smul]
  exact S.loss_mem ((hΦ.cj c c.2 w hw).mono (by omega))

/-- The conjugates of `x` span level `9`. -/
theorem spans (hΦ : Φ.Ok m Q.b) (x : A) (a : Fin 9 → 𝓞 F) (hs : wt a x = S.c 8)
    {y : A} (hy : y ∈ S.L 9) :
    ∃ z : Φ.C → ℤ, pj F y - ∑ c : Φ.C, z c • cj (k := F) c.1 x ∈ S.L 10 := by
  obtain ⟨w, hw, rfl⟩ := S.elim hy
  have hM := Q.M_ne'
  have hd : (Φ.d : F) ≠ 0 := Nat.cast_ne_zero.2 Φ.hd
  have hc := S.c_ne 8
  have h9 : S.c 9 = S.c 8 * Q.M := by rw [S.c_add 8 1, pow_one]
  have h10 : S.c 10 = S.c 8 * Q.M * Q.M := by rw [S.c_add 8 2]; ring
  let β : Fin 9 → F := fun j ↦ Q.M * ((3 : F)⁻¹ * (Φ.d : F)⁻¹ * co F j w)
  have hβ : ∀ j, Sm m 0 (β j) := fun j ↦
    sm_of_bd (k := 0) Q.hm (Q.sm_M1.mono (by omega))
      (((Bn.mul (Q.third : Bn m Q.b _) hΦ.d).mul (Bn.of_sm (b := 0) (hw j))))
  choose ω hω using fun j ↦ exists_int_near_sm Q.hm (hβ j) (Q.B * 3)
  choose z hz using fun j ↦ Φ.hz (fun i ↦ ω j * a i) j
  refine ⟨fun c ↦ ∑ j, z j c, ?_⟩
  have hz' : ∀ j, ∑ c : Φ.C, z j c • cj (k := F) c.1 x =
      ((Φ.d : F) * (ω j * S.c 8)) • prA F (ob F A j) := fun j ↦ by
    rw [hz, ← hs, smul_smul, wt, Finset.mul_sum (a := (ω j : F))]
    simp only [co, RingOfIntegers.coe_eq_algebraMap, map_mul, mul_assoc]
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm, pj, prA_smul, ← sum_prA (F := F) w, smul_smul, Finset.smul_sum]
  simp only [hz', ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ ↦ ?_
  rw [smul_smul, ← sub_smul]
  refine S.mem_L_of (b := Q.b) ?_ (Q.prb _ (co_ob j))
  rw [show ((3 : F)⁻¹ * S.c 9 * co F j w - Φ.d * (ω j * S.c 8)) / S.c 10 =
    Φ.d * ((β j - ω j) / (Q.M : F) ^ 2) by rw [h9, h10]; simp only [β]; field_simp]
  refine (sm_natCast _).mul_left ?_
  rw [sm_iff_div Q.hm, div_div, Bd.M, Nat.cast_pow, ← pow_mul, ← pow_add, ← sm_iff_div Q.hm]
  exact (hω j).mono (by have := Q.le_B; omega)

end Sc

theorem co_wt (a : Fin 9 → 𝓞 F) (x : A) :
    wt a x = 3 * ∑ i, (a i : F) * co F i x - tr F x * ∑ i, (a i : F) * co F i (1 : A) := by
  simp only [wt, prA, co, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem exists_sc_aux (Q : Bd F A m) (hne : ∃ v : Pl F, Abv m v) {s e1 : F} {w : A}
    (hs0 : s ≠ 0) (hsd : Sm m (Q.B * 10) s) (hw : Co F m 0 w) (he : Bn m Q.b e1)
    (h : nr F (s • w + 1) = 1) :
    ∃ S : Sc Q, 3 * s - tr F (s • w) * e1 = S.c 8 ∧ s • w ∈ S.L 7 := by
  have hB := Q.le_B
  obtain ⟨τ, hτ, e⟩ := Q.tr_sq (hsd.mono (Nat.zero_le _)) hw h
  let u : F := 1 - s * ((3 : F)⁻¹ * (τ * e1))
  have hu : Nr m 1 u := by
    rw [Nr, show u - 1 = -(s * ((3 : F)⁻¹ * (τ * e1))) by simp only [u]; ring]
    have h1 : 1 ≤ Q.B := Nat.le_add_left _ _
    exact (sm_of_bd Q.hm (hsd.mono (by omega))
      (Bn.mul (Q.third : Bn m Q.b _) (hτ.mul he))).neg
  have hu0 : u ≠ 0 := nr_ne_zero hu one_ne_zero hne
  have hM := Q.M_ne'
  have hσ : Sm m Q.B (3 * s * u / (Q.M : F) ^ 8) := by
    rw [sm_iff_div Q.hm, div_div, Bd.M, Nat.cast_pow, ← pow_mul, ← pow_add, ← sm_iff_div Q.hm]
    exact (((sm_ofNat 3).mul_left hsd).mul_right hu.sm).mono (by omega)
  let S : Sc Q := ⟨_, div_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero hs0) hu0)
    (pow_ne_zero _ hM), hσ⟩
  have h8 : S.c 8 = 3 * s * u := div_mul_cancel₀ _ (pow_ne_zero _ hM)
  refine ⟨S, by rw [h8, e]; simp only [u]; ring, ?_⟩
  have : s • w = S.c (7 + 1) • ((3 : F)⁻¹ * u⁻¹) • w := by
    rw [smul_smul, h8]; congr 1; field_simp
  rw [this]
  refine S.loss_mem (Bc.mono (j := Q.b + 0) (Bc.smul ?_ (Bc.of_co hw)) (by omega))
  rw [mul_comm]
  exact Bn.smul (hu.inv one_ne_zero).sm Q.third

/-- A scale adapted to a deep element `x`. -/
theorem exists_sc (Q : Bd F A m) (hne : ∃ v : Pl F, Abv m v) {x : A} (hx0 : x ≠ 0)
    (hx : Co F m (Q.B * 10) x) (h : nr F (x + 1) = 1) :
    ∃ (S : Sc Q) (a : Fin 9 → 𝓞 F), wt a x = S.c 8 ∧ x ∈ S.L 7 := by
  obtain ⟨a, hs0, hs⟩ := exists_weights (n := 8) Q.hm hne (fun i ↦ co F i x) (by
    by_contra! h0
    exact hx0 ((ob F A).ext_elem fun i ↦ by simpa [co] using h0 i))
  have he : Bn m Q.b (∑ i, (a i : F) * co F i (1 : A)) := by
    unfold Bn; rw [Finset.mul_sum]
    refine sm_sum _ _ fun i _ ↦ ?_
    rw [mul_left_comm, ← co_smul]
    exact (sm_int (a i)).mul (Q.one i)
  obtain ⟨S, h1, h2⟩ := exists_sc_aux Q hne hs0
    (sm_sum _ _ fun i _ ↦ (sm_int (a i)).mul_left (hx i)) (w := _⁻¹ • x)
    (fun i ↦ by rw [co_smul, ← div_eq_inv_mul]; exact hs i) he
    (by rwa [smul_inv_smul₀ hs0])
  rw [smul_inv_smul₀ hs0] at h1 h2
  exact ⟨S, a, (co_wt a x).trans h1, h2⟩

end

end LatticeDecay.Ei
end
