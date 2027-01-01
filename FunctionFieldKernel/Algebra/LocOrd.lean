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

public import FunctionFieldKernel.Algebra.Place
public import FunctionFieldKernel.Algebra.Order
public import FunctionFieldKernel.Algebra.Integral

/-!
# Lattices and orders over `O_v`; the unique maximal order at a ramified place
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Algebra

open IsDedekindDomain HeightOneSpectrum NumberField Submodule

variable {Fc : Type} [Field Fc] [FFld Fc] {v : FP Fc} {a b : Kv v}

theorem inR_ov {c : Kv v} : InR (Ov v) c ↔ ‖c‖ ≤ 1 :=
  ⟨fun ⟨r, hr⟩ => hr ▸ mem_Ov.1 r.2, fun h => ⟨⟨c, mem_Ov.2 h⟩, rfl⟩⟩

theorem mem_std_ov {x : Q (Kv v) a b} : x ∈ std (Ov v) a b ↔ Bd 1 x :=
  forall_congr' fun _ => inR_ov

theorem lsmul {L : Submodule (Ov v) (Q (Kv v) a b)} {c : Kv v} (hc : ‖c‖ ≤ 1)
    {x : Q (Kv v) a b} (hx : x ∈ L) : c • x ∈ L := smul_mem_of_inR (inR_ov.2 hc) hx

theorem mem_scale_std {c : Kv v} (hc : c ≠ 0) {x : Q (Kv v) a b} :
    x ∈ scale c (std (Ov v) a b) ↔ Bd ‖c‖ x := by
  rw [mem_scale_iff hc, mem_std_ov, ← bd_smul_iff (C := ‖c‖) (x := x) (inv_ne_zero hc), norm_inv,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]

theorem scale_mono_norm {c d : Kv v} (hd : d ≠ 0) (h : ‖c‖ ≤ ‖d‖)
    (L : Submodule (Ov v) (Q (Kv v) a b)) : scale c L ≤ scale d L :=
  scale_le fun x hx => (mem_scale_iff hd).2 (by
    rw [smul_smul]; refine lsmul ?_ hx
    rw [norm_mul, norm_inv, ← div_eq_inv_mul]; exact (div_le_one (norm_pos_iff.2 hd)).2 h)

theorem scale_congr_norm {c d : Kv v} (hc : c ≠ 0) (h : ‖c‖ = ‖d‖)
    (L : Submodule (Ov v) (Q (Kv v) a b)) : scale c L = scale d L :=
  le_antisymm (scale_mono_norm (norm_ne_zero_iff.1 (h ▸ norm_ne_zero_iff.2 hc)) h.le L)
    (scale_mono_norm hc h.ge L)

theorem scale_le_of_le_one {c : Kv v} (h : ‖c‖ ≤ 1) (L : Submodule (Ov v) (Q (Kv v) a b)) :
    scale c L ≤ L := scale_le fun _ hx => lsmul h hx

/-- A local lattice is sandwiched between two balls. -/
theorem IsLat.balls {L : Submodule (Ov v) (Q (Kv v) a b)} (hL : IsLat L) :
    ∃ c : Kv v, c ≠ 0 ∧ ‖c‖ ≤ 1 ∧ (∀ x, Bd ‖c‖ x → x ∈ L) ∧ ∀ x ∈ L, Bd ‖c‖⁻¹ x := by
  obtain ⟨r, hr, h1, h2⟩ := hL.sandwich
  refine ⟨_, hr, mem_Ov.1 r.2, fun x hx => h1 ((mem_scale_std hr).2 hx), fun x hx => ?_⟩
  have := (mem_scale_std (inv_ne_zero hr)).1 (le_scale_inv hr h2 hx)
  rwa [norm_inv] at this

theorem IsLat.bdd {L : Submodule (Ov v) (Q (Kv v) a b)} (hL : IsLat L) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ L, Bd C x :=
  let ⟨_, hc, _, _, h⟩ := hL.balls; ⟨_, inv_pos.2 (norm_pos_iff.2 hc), h⟩

theorem IsLat.nbhd {L : Submodule (Ov v) (Q (Kv v) a b)} (hL : IsLat L) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, Bd C x → x ∈ L :=
  let ⟨_, hc, _, h, _⟩ := hL.balls; ⟨_, norm_pos_iff.2 hc, h⟩

theorem exists_pi_pow_le {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ‖pi v ^ n‖ ≤ ε :=
  let ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_pi_lt v); ⟨n, by rw [norm_pow]; exact hn.le⟩

theorem isLat_of_balls {L : Submodule (Ov v) (Q (Kv v) a b)} {r C : ℝ} (hr : 0 < r)
    (h1 : ∀ x, Bd r x → x ∈ L) (h2 : ∀ x ∈ L, Bd C x) : IsLat L := by
  obtain ⟨n, hn⟩ := exists_pi_pow_le (v := v) (lt_min hr (inv_pos.2 (lt_max_of_lt_left one_pos) :
    0 < (max 1 C)⁻¹))
  have hc : pi v ^ n ≠ 0 := pow_ne_zero _ (pi_ne_zero v)
  refine IsLat.of_sandwich hc (fun x hx => h1 x (((mem_scale_std hc).1 hx).mono
    (hn.trans (min_le_left _ _)))) (scale_le fun x hx => mem_std_ov.2 (((h2 x hx).smul _).mono ?_))
  have hC : 0 < max 1 C := lt_max_of_lt_left one_pos
  calc ‖pi v ^ n‖ * C ≤ (max 1 C)⁻¹ * max 1 C :=
        mul_le_mul (hn.trans (min_le_right _ _)) (le_max_right _ _)
          ((norm_nonneg _).trans (h2 0 L.zero_mem 0)) (inv_pos.2 hC).le
    _ = 1 := inv_mul_cancel₀ hC.ne'

/-- Elements of local orders have integral norm and trace. -/
theorem IsOrder.integral {O : Submodule (Ov v) (Q (Kv v) a b)} (hO : IsOrder O)
    {x : Q (Kv v) a b} (hx : x ∈ O) : ‖nrd x‖ ≤ 1 ∧ ‖trd x‖ ≤ 1 :=
  let ⟨_, _, h⟩ := hO.bdd; integral_of_bounded (S := O) h (fun _ hx _ hy => hO.mul_mem hx hy) hx

theorem IsOrder.lstar {O : Submodule (Ov v) (Q (Kv v) a b)} (hO : IsOrder O)
    {x : Q (Kv v) a b} (hx : x ∈ O) : star x ∈ O := hO.star_mem hx (inR_ov.2 (hO.integral hx).2)

theorem exists_lmaxOrder (ha : a ≠ 0) (hb : b ≠ 0) {O : Submodule (Ov v) (Q (Kv v) a b)}
    (hO : IsOrder O) : ∃ M, O ≤ M ∧ IsMaxOrder M :=
  exists_maxOrder_ge ha hb (fun _ hM _ hx => inR_ov.2 (hM.integral hx).2) hO

/-- An order as a subring. -/
def IsOrder.toSubring {R F : Type} [CommRing R] [Field F] [Algebra R F] {a b : F}
    {O : Submodule R (Q F a b)} (hO : IsOrder O) : Subring (Q F a b) where
  carrier := O
  mul_mem' hx hy := hO.mul_mem hx hy
  one_mem' := hO.one_mem
  add_mem' := O.add_mem
  zero_mem' := O.zero_mem
  neg_mem' := O.neg_mem

/-! ### Ramified places -/

section Ram

variable (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬ Splits a b)

/-- The valuation ring of the division algebra `D_v`. -/
def ramOrd : Submodule (Ov v) (Q (Kv v) a b) where
  carrier := {x | ‖nrd x‖ ≤ 1}
  add_mem' := nrd_add_le_one ha hb h
  zero_mem' := by simp
  smul_mem' r x hx := by
    change ‖nrd (r • x)‖ ≤ 1
    rw [rsmul r, nrd_smul, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_Ov.1 r.2))).trans hx

variable {ha hb h}

theorem mem_ramOrd {x : Q (Kv v) a b} : x ∈ ramOrd ha hb h ↔ ‖nrd x‖ ≤ 1 := Iff.rfl

theorem bd_nrd_le_one {x : Q (Kv v) a b} (hx : Bd (mulC a b)⁻¹ x) : ‖nrd x‖ ≤ 1 := by
  have h1 : 1 ≤ mulC a b := one_le_mulC
  have h0 : 0 < mulC a b := one_pos.trans_le h1
  refine hx.nrd.trans ?_
  rw [mul_inv_cancel₀ h0.ne', one_mul]; exact inv_le_one_of_one_le₀ h1

theorem isOrder_ramOrd : IsOrder (ramOrd ha hb h) := by
  have h0 : 0 < mulC a b := one_pos.trans_le one_le_mulC
  -- bound on coordinates
  set g : ℝ := min (min ‖gram a b 0‖ ‖gram a b 1‖) (min ‖gram a b 2‖ ‖gram a b 3‖) with hg
  have gp : ∀ i, 0 < ‖gram a b i‖ := fun i => norm_pos_iff.2 (gram_ne_zero ha hb i)
  have g0 : 0 < g := lt_min (lt_min (gp 0) (gp 1)) (lt_min (gp 2) (gp 3))
  have gle : ∀ i, g ≤ ‖gram a b i‖ := fun i => by
    fin_cases i
    · exact min_le_of_left_le (min_le_left _ _)
    · exact min_le_of_left_le (min_le_right _ _)
    · exact min_le_of_right_le (min_le_left _ _)
    · exact min_le_of_right_le (min_le_right _ _)
  obtain ⟨n, hn⟩ := exists_pi_pow_le (v := v) (inv_pos.2 h0)
  have hc : 0 < ‖pi v ^ n‖ := norm_pos_iff.2 (pow_ne_zero _ (pi_ne_zero v))
  refine ⟨isLat_of_balls (inv_pos.2 h0) (C := (‖pi v ^ n‖ * g)⁻¹) (fun x hx => bd_nrd_le_one hx)
    fun x hx i => ?_, (valRing ha hb h).one_mem, fun _ _ => (valRing ha hb h).mul_mem⟩
  have hb' : ‖nrd (pi v ^ n • (bas i : Q (Kv v) a b))‖ ≤ 1 := bd_nrd_le_one fun j => by
    refine le_trans ?_ hn
    simp only [coord_smul, bas, coord_ofCoord, Pi.single_apply]
    split_ifs <;> simp
  have := trd_le_one_of_nrd ha hb h (x := x * pi v ^ n • bas i) ((valRing ha hb h).mul_mem hx hb')
  rw [mul_smul_comm, trd_smul, trd_mul_bas, norm_mul, norm_mul, ← mul_assoc] at this
  rw [← one_div, le_div_iff₀' (mul_pos hc g0)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gle i) hc.le)
    (norm_nonneg _)).trans this

theorem le_ramOrd {O : Submodule (Ov v) (Q (Kv v) a b)} (hO : IsOrder O) : O ≤ ramOrd ha hb h :=
  fun _ hx => (hO.integral hx).1

theorem isMaxOrder_ramOrd : IsMaxOrder (ramOrd ha hb h) :=
  ⟨isOrder_ramOrd, fun _ hM _ => le_ramOrd hM⟩

include ha hb h in
/-- At a ramified place the valuation ring is the unique maximal order. -/
theorem isMaxOrder_iff_ram {O : Submodule (Ov v) (Q (Kv v) a b)} :
    IsMaxOrder O ↔ ∀ x, x ∈ O ↔ ‖nrd x‖ ≤ 1 :=
  ⟨fun hO x => by rw [hO.eq_of_le (isOrder_ramOrd (ha := ha) (hb := hb) (h := h)) (le_ramOrd hO.1)]; rfl,
    fun hO => (Submodule.ext hO : O = ramOrd ha hb h) ▸ isMaxOrder_ramOrd⟩

end Ram

end KernelCore.Algebra

end
