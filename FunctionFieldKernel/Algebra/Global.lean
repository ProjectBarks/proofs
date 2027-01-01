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

public import FunctionFieldKernel.Algebra.SplitOrd

/-!
# Global orders, localization and completion of lattices
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Algebra

open IsDedekindDomain HeightOneSpectrum NumberField Submodule

variable {Fc : Type} [Field Fc] [FFld Fc] {a b : Fc}

/-- Global submodules. -/
abbrev GMod (a b : Fc) := Submodule (OInt Fc) (Q Fc a b)
/-- Local submodules. -/
abbrev LMod (a b : Fc) (v : FP Fc) := Submodule (Ov v) (Dv a b v)

theorem isOrder_iff {O : GMod a b} : KernelCore.IsOrder O ↔ IsOrder O :=
  ⟨fun h => ⟨⟨h.fg, full_of_span h.span⟩, h.one_mem, fun x y hx hy => h.mul_mem x hx y hy⟩,
    fun h => ⟨h.fg, h.one_mem, fun _ hx _ hy => h.mul_mem hx hy, h.span_eq_top⟩⟩

theorem isMaxOrder_iff {O : GMod a b} : KernelCore.IsMaxOrder O ↔ IsMaxOrder O :=
  ⟨fun h => ⟨isOrder_iff.1 h.1, fun _ hM hle => h.2 (isOrder_iff.2 hM) hle⟩,
    fun h => ⟨isOrder_iff.2 h.1, fun _ hM hle => h.2 (isOrder_iff.1 hM) hle⟩⟩

theorem gsmul (r : OInt Fc) (x : Q Fc a b) : r • x = (r : Fc) • x := rsmul r x

theorem qemb_smul (v : FP Fc) (r : OInt Fc) (x : Q Fc a b) :
    qemb v (r • x) = emb v (r : Fc) • qemb v x := by rw [gsmul, qmap_smul]

theorem inR_iff {c : Fc} : InR (OInt Fc) c ↔ ∀ v : FP Fc, ‖emb v c‖ ≤ 1 :=
  ⟨fun ⟨r, hr⟩ v => hr ▸ norm_int_le v r, exists_int_of_norm_le⟩

theorem ne_zero_of_map {r : OInt Fc} (h : algebraMap (OInt Fc) Fc r ≠ 0) : r ≠ 0 := fun e => h (by simp [e])

/-! ### Integrality and maximal orders -/

theorem IsLat.gbdd {L : GMod a b} (hL : IsLat L) :
    ∃ r : OInt Fc, r ≠ 0 ∧ (∀ x ∈ L, ∀ (v : FP Fc) i, ‖emb v r‖ * ‖emb v (coord x i)‖ ≤ 1) ∧
      ∀ x, (∀ i, InR (OInt Fc) (coord x i)) → r • x ∈ L := by
  obtain ⟨r, hr, h1, h2⟩ := hL.sandwich
  refine ⟨r, ne_zero_of_map hr, fun x hx v i => ?_, fun x hx => ?_⟩
  · have := h2 (smul_mem_scale _ hx) i
    rw [coord_smul] at this
    have := inR_iff.1 this v
    rwa [map_mul, norm_mul] at this
  · rw [gsmul]; exact h1 (smul_mem_scale _ hx)

/-- Elements of global orders have integral norm and trace. -/
theorem IsOrder.gintegral {O : GMod a b} (hO : IsOrder O) {x : Q Fc a b} (hx : x ∈ O) :
    InR (OInt Fc) (nrd x) ∧ InR (OInt Fc) (trd x) := by
  obtain ⟨r, hr, h, -⟩ := hO.gbdd
  have key : ∀ v : FP Fc, ‖emb v (nrd x)‖ ≤ 1 ∧ ‖emb v (trd x)‖ ≤ 1 := fun v => by
    have hp : 0 < ‖emb v (r : Fc)‖ := norm_pos_iff.2 (emb_ne_zero v (int_ne_zero hr))
    have := integral_of_bounded (S := qemb v '' (O : Set (Q Fc a b))) (C := ‖emb v (r : Fc)‖⁻¹)
      (by
        rintro _ ⟨y, hy, rfl⟩ i
        rw [coord_qmap, ← one_div, le_div_iff₀' hp]; exact h y hy v i)
      (by rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩; exact ⟨_, hO.mul_mem hy hz, map_mul _ _ _⟩)
      ⟨x, hx, rfl⟩
    rwa [nrd_qmap, trd_qmap] at this
  exact ⟨inR_iff.2 fun v => (key v).1, inR_iff.2 fun v => (key v).2⟩

theorem IsOrder.gstar {O : GMod a b} (hO : IsOrder O) {x : Q Fc a b} (hx : x ∈ O) : star x ∈ O :=
  hO.star_mem hx (hO.gintegral hx).2

theorem exists_gmaxOrder_ge (ha : a ≠ 0) (hb : b ≠ 0) {O : GMod a b} (hO : KernelCore.IsOrder O) :
    ∃ M, O ≤ M ∧ KernelCore.IsMaxOrder M :=
  let ⟨M, h1, h2⟩ := exists_maxOrder_ge ha hb (fun _ hM _ hx => (hM.gintegral hx).2)
    (isOrder_iff.1 hO); ⟨M, h1, isMaxOrder_iff.2 h2⟩

theorem exists_gmaxOrder (ha : a ≠ 0) (hb : b ≠ 0) : ∃ O : GMod a b, KernelCore.IsMaxOrder O :=
  let ⟨_, hO⟩ := exists_order (R := (OInt Fc)) (a := a) (b := b)
  let ⟨M, _, hM⟩ := exists_gmaxOrder_ge ha hb (isOrder_iff.2 hO); ⟨M, hM⟩

/-! ### Localization -/

theorem notMem_mul {v : FP Fc} {s t : OInt Fc} (hs : s ∉ v.asIdeal) (ht : t ∉ v.asIdeal) :
    s * t ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem h).elim hs ht

theorem one_notMem (v : FP Fc) : (1 : OInt Fc) ∉ v.asIdeal :=
  fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

/-- The localization of `L` at `v`, inside `D`. -/
def locz (v : FP Fc) (L : GMod a b) : GMod a b where
  carrier := {x | ∃ s : OInt Fc, s ∉ v.asIdeal ∧ s • x ∈ L}
  add_mem' := fun ⟨s, hs, hx⟩ ⟨t, ht, hy⟩ => ⟨s * t, notMem_mul hs ht, by
    rw [smul_add]
    exact L.add_mem (by rw [mul_comm, mul_smul]; exact L.smul_mem t hx)
      (by rw [mul_smul]; exact L.smul_mem s hy)⟩
  zero_mem' := ⟨1, one_notMem v, by simp⟩
  smul_mem' r x := fun ⟨s, hs, hx⟩ => ⟨s, hs, by rw [smul_comm]; exact L.smul_mem r hx⟩

theorem mem_locz {v : FP Fc} {L : GMod a b} {x : Q Fc a b} :
    x ∈ locz v L ↔ ∃ s : OInt Fc, s ∉ v.asIdeal ∧ s • x ∈ L := Iff.rfl

theorem le_locz (v : FP Fc) (L : GMod a b) : L ≤ locz v L :=
  fun x hx => ⟨1, one_notMem v, by rwa [one_smul]⟩

theorem locz_mono (v : FP Fc) {L M : GMod a b} (h : L ≤ M) : locz v L ≤ locz v M :=
  fun _ ⟨s, hs, hx⟩ => ⟨s, hs, h hx⟩

/-- The ideal of denominators of `x` with respect to `L`. -/
def den (L : GMod a b) (x : Q Fc a b) : Ideal (OInt Fc) := L.comap (LinearMap.toSpanSingleton _ _ x)

theorem mem_den {L : GMod a b} {x : Q Fc a b} {r : OInt Fc} : r ∈ den L x ↔ r • x ∈ L := Iff.rfl

theorem mem_of_forall_locz {L : GMod a b} {x : Q Fc a b} (h : ∀ v, x ∈ locz v L) : x ∈ L := by
  by_contra hx
  have hne : den L x ≠ ⊤ := fun e => hx (by
    have : (1 : OInt Fc) ∈ den L x := e ▸ mem_top
    rwa [mem_den, one_smul] at this)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨s, hs, hsx⟩ := h ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM
    (OInt.not_isField Fc)⟩
  exact hs (hle hsx)

theorem le_of_forall_locz {L M : GMod a b} (h : ∀ v, locz v L ≤ locz v M) : L ≤ M :=
  fun _ hx => mem_of_forall_locz fun v => h v (le_locz v L hx)

theorem exists_supp {W : Set (FP Fc)} {D : Ideal (OInt Fc)} (hD : D ≠ ⊥)
    (h : ∀ v : FP Fc, v ∉ W → ¬ D ≤ v.asIdeal) : ∃ s ∈ D, Supp W s := by
  have hmem : D ∈ nonZeroDivisors (Ideal (OInt Fc)) := mem_nonZeroDivisors_of_ne_zero hD
  set n := Fintype.card (ClassGroup (OInt Fc))
  have hn : n ≠ 0 := Fintype.card_ne_zero
  obtain ⟨s, hs⟩ : (D ^ n).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hmem n), ← pow_card_eq_one (x := ClassGroup.mk0 ⟨D, hmem⟩),
      ← map_pow]; rfl
  refine ⟨s, Ideal.pow_le_self hn (hs ▸ mem_span_singleton_self s), fun e => ?_, fun v hv => ?_⟩
  · exact pow_ne_zero n hD (by rw [hs, e]; simp)
  · by_contra hvW
    exact h v hvW (v.isPrime.le_of_pow_le (hs.trans_le ((Ideal.span_singleton_le_iff_mem _).2 hv)))

theorem inOS_iff_locz {W : Set (FP Fc)} {L : GMod a b} (hL : IsLat L) {x : Q Fc a b} :
    InOS L W x ↔ ∀ v ∉ W, x ∈ locz v L := by
  refine ⟨fun ⟨s, hs, hx⟩ v hv => ⟨s, fun h => hv (hs.2 v h), hx⟩, fun h => ?_⟩
  obtain ⟨r, hr, hrx⟩ := hL.full x
  have hD : den L x ≠ ⊥ := fun e => ne_zero_of_map hr (by
    have : r ∈ den L x := by rw [mem_den, rsmul r]; exact hrx
    rwa [e] at this)
  obtain ⟨s, hs, hsupp⟩ := exists_supp (W := W) hD fun v hv hle =>
    let ⟨s, hs, hsx⟩ := h v hv; hs (hle hsx)
  exact ⟨s, hsupp, hs⟩

end KernelCore.Algebra

end
