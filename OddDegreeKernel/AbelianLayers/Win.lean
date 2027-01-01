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

public import OddDegreeKernel.AbelianLayers.Seed
import all OddDegreeKernel.AbelianLayers.Seed

/-! # The rank bound in a representation of a group containing `SL_n(ℚ_v)` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.AB

noncomputable section

open OddDegreeKernel Inputs NA Module Finset

variable {Z : Setup} {v : Place} {F V A : Type*} [Field F] [AddCommGroup V] [Module F V] [Group A]

theorem rr_of_mem {N : ℕ} {d : Tor Z v} (h : Tor.emb v d ∈ Cg Z v N) : Tor.rr v N d = 1 := by
  rw [Tor.rr_apply, (Tor.rd_eq_one_iff _ _).2 h]; exact map_one (Tor.ratioHom _ _)

theorem dp2_sc_sub {N : ℕ} {d : Tor Z v} (h : Tor.emb v d ∈ Cg Z v N) {x : Vc Z v}
    (hx : Dp2 0 x) : Dp2 N (sc d.r x - x) := by
  have := dp2_r_sub (t := d) (t' := 1) (by rw [rr_of_mem h, map_one]) hx
  rwa [Tor.r_one, sc_one] at this

theorem Acts.mono {Zs Zs' : Submodule F V} {T : Vc Z v → End F V} {N : ℕ}
    (h : Acts Zs T N) (hle : Zs' ≤ Zs) (hm : ∀ x, Dp2 0 x → ∀ z ∈ Zs', T x z ∈ Zs') :
    Acts Zs' T N := ⟨hm, h.add, fun x hx z hz => h.fix x hx z (hle hz)⟩

variable (ρ : Representation F A V) (inc : G3 Z v →* A)

/-- The restriction to `SL₃(ℚ_v)`. -/
abbrev locR : Representation F (G3 Z v) V := ρ.comp inc

/-- `g` preserves `Y` and acts on `SL₃(ℚ_v)` by conjugation as the torus element `d`. -/
structure Tw (Y : Submodule F V) (g : A) (d : Tor Z v) : Prop where
  mem : ∀ z ∈ Y, ρ g z ∈ Y
  comm : ∀ k : G3 Z v, (∀ d' : Tor Z v, Commute (Tor.emb v d') k) → Commute g (inc k)
  twist : ∀ x, g * inc (un x) = inc (un (sc d.r x)) * g

/-- The vectors of `Y` fixed by the unipotent group and the torus at depth `N`. -/
def base (Y : Submodule F V) (N : ℕ) : Submodule F V :=
  Y ⊓ fixU (locR ρ inc) N ⊓
    fixAll (fun d : Tor Z v => ρ (inc (Tor.emb v d))) fun d => Tor.emb v d ∈ Cg Z v N

/-- The vectors of `base` that are pure along every axis. -/
def zp (Y : Submodule F V) (n : ℕ) : Submodule F V :=
  base ρ inc Y (n + 1) ⊓ ⨅ i, disp (unT (locR ρ inc)) (base ρ inc Y (n + 1)) (ax v i n)

variable {ρ inc} {Y : Submodule F V} {n N : ℕ} {g : A} {d : Tor Z v} {z : V}

theorem mem_base : z ∈ base ρ inc Y N ↔ (z ∈ Y ∧ z ∈ fixU (locR ρ inc) N) ∧
    ∀ d : Tor Z v, Tor.emb v d ∈ Cg Z v N → ρ (inc (Tor.emb v d)) z = z := by
  rw [base, Submodule.mem_inf, Submodule.mem_inf, mem_fixAll]

theorem base_le : base ρ inc Y N ≤ Y := fun _ h => (mem_base.1 h).1.1

theorem acts_base (hY : ∀ x, Dp2 0 x → ∀ z ∈ Y, ρ (inc (un x)) z ∈ Y) :
    Acts (base ρ inc Y N) (unT (locR ρ inc)) N := by
  refine acts_of_le (fun _ h => (mem_base.1 h).1.2) fun x hx z hz => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_base.1 hz
  refine mem_base.2 ⟨⟨hY x hx z h1, (acts_fixU N).mem x hx z h2⟩, fun d hd => ?_⟩
  change ρ (inc _) (ρ (inc (un x)) z) = _
  rw [rep_swap ρ (g' := inc (un (sc d.r x))) (h' := inc (Tor.emb v d))
    (by rw [← map_mul, ← map_mul, d.emb_mul_un]), h3 d hd]
  exact (acts_fixU N).congr (dp2_sc_sub hd hx) h2

theorem Tw.twBase (h : Tw ρ inc Y g d) : Twists (base ρ inc Y N) (unT (locR ρ inc)) (ρ g) d.r where
  twist x z := rep_swap ρ (h.twist x) z
  mem z hz := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_base.1 hz
    refine mem_base.2 ⟨⟨h.mem z h1, mem_fixU.2 fun x hx => ?_⟩, fun d' hd' => ?_⟩
    · have e : sc d.r (sc (d⁻¹).r x) = x := by
        rw [sc_sc, ← Tor.r_mul, mul_inv_cancel, Tor.r_one, sc_one]
      change ρ (inc (un x)) (ρ g z) = _
      rw [← e, ← rep_swap ρ (h.twist _)]
      exact congrArg _ (mem_fixU.1 h2 _ (hx.mul_left (d⁻¹).r_mem))
    · rw [← rep_comm ρ (h.comm _ fun d'' => isDiag_commute d''.isDiag d'.isDiag), h3 d' hd']

theorem mem_zp_iff : z ∈ zp ρ inc Y n ↔ z ∈ base ρ inc Y (n + 1) ∧
    ∀ i, z ∈ disp (unT (locR ρ inc)) (base ρ inc Y (n + 1)) (ax v i n) := by
  rw [zp, Submodule.mem_inf, Submodule.mem_iInf]

theorem zp_le : zp ρ inc Y n ≤ base ρ inc Y (n + 1) := inf_le_left

section
variable (hB : Acts (base ρ inc Y (n + 1)) (unT (locR ρ inc)) (n + 1))
include hB

theorem acts_zp : Acts (zp ρ inc Y n) (unT (locR ρ inc)) (n + 1) :=
  hB.mono zp_le fun x hx _ hz => mem_zp_iff.2 ⟨hB.mem x hx _ (zp_le hz), fun i =>
    disp_comm (hB.mem x hx) (hB.comm x _) ((mem_zp_iff.1 hz).2 i)⟩

theorem Tw.zp (h : Tw ρ inc Y g d) : Twists (zp ρ inc Y n) (unT (locR ρ inc)) (ρ g) d.r :=
  ⟨fun _ hz => mem_zp_iff.2 ⟨h.twBase.mem _ (zp_le hz), fun i =>
    hB.disp_twist (ax_mem0 i n) h.twBase (exists_nsmul_ax' d.r_mem i) ((mem_zp_iff.1 hz).2 i)⟩,
    fun x z => rep_swap ρ (h.twist x) z⟩

theorem IsSeed.mem_zp (hp : (v.prime : F) ≠ 0) (h : IsSeed (locR ρ inc) n z)
    (hz : z ∈ base ρ inc Y (n + 1)) : z ∈ zp ρ inc Y n :=
  mem_zp_iff.2 ⟨hz, fun i => hB.disp_of_nrm hp (ax_mem0 i n) hz (h.pure i)⟩

omit hB in
theorem zp_le_aug (_ : Acts (base ρ inc Y (n + 1)) (unT (locR ρ inc)) (n + 1)) (hn : 1 ≤ n) {H : Subgroup A} (hH : ∀ k ∈ Cg Z v 1, inc k ∈ H) :
    zp ρ inc Y n ≤ aug ρ H Y := fun z hz => by
  obtain ⟨i⟩ : Nonempty (Ix Z) := inferInstance
  obtain ⟨w, hw, rfl⟩ := (mem_zp_iff.1 hz).2 i
  exact sub_mem_aug (hH _ (un_mem_Cg.2 ((ax_mem i n).mono hn))) (base_le hw)

end

theorem Tw.tor (hY : ∀ d : Tor Z v, ∀ z ∈ Y, ρ (inc (Tor.emb v d)) z ∈ Y) (d : Tor Z v) :
    Tw ρ inc Y (inc (Tor.emb v d)) d :=
  ⟨hY d, fun _ hk => (hk d).map inc, fun x => by rw [← map_mul, ← map_mul, d.emb_mul_un]⟩

/-- **The rank bound.** -/
theorem le_dispRank_aug [FiniteDimensional F Y] (hp : (v.prime : F) ≠ 0)
    (hU : ∀ x, Dp2 0 x → ∀ z ∈ Y, ρ (inc (un x)) z ∈ Y)
    (hT : ∀ d : Tor Z v, ∀ z ∈ Y, ρ (inc (Tor.emb v d)) z ∈ Y)
    {H : Submodule F V} (hHY : H ≤ Y) (hH : zp ρ inc Y n ≤ H) (hne : zp ρ inc Y n ≠ ⊥)
    {k : ℕ} (hk : k < n + 1) {τ σ : Tor Z v} (hP : GPair k τ σ) {g h : A}
    (hg : Tw ρ inc Y g τ) (hh : Tw ρ inc Y h σ)
    (hgτ : ∀ z ∈ Y, ρ g z = ρ (inc (Tor.emb v τ)) z) :
    v.prime ^ (n + 1) ≤ 3 * dispRank (H ⊓ fixedBy (ρ g)) (ρ h) := by
  have hB := acts_base (N := n + 1) hU
  have hle := zp_le (ρ := ρ) (inc := inc) (Y := Y) (n := n)
  have hY := hle.trans base_le
  have hpow : ∀ i, ∀ z ∈ Y, (ρ g ^ i) z = ρ (inc (Tor.emb v τ ^ i)) z := fun i z hz => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', End.mul_apply, ih, hgτ _ (by rw [← map_pow]; exact hT _ z hz), ← rep_mul,
        ← map_mul, ← pow_succ']
  have : FiniteDimensional F H := Submodule.finiteDimensional_of_le hHY

  have hRs : ∀ d : Tor Z v, ∀ z ∈ zp ρ inc Y n, ∃ z' ∈ zp ρ inc Y n,
      ρ (inc (Tor.emb v d)) z' = z := fun d z hz =>
    ⟨_, ((Tw.tor hT d⁻¹).zp hB).mem z hz, by rw [map_inv, map_inv, ρ.self_inv_apply]⟩
  have hts : ∀ z ∈ zp ρ inc Y n, ρ h (ρ g z) = ρ g (ρ h z) := fun z hz => by
    rw [hgτ z (hY hz), hgτ _ (hh.mem z (hY hz))]
    exact rep_comm ρ (hh.comm _ fun d => isDiag_commute d.isDiag τ.isDiag) z
  have htr : ∀ z ∈ zp ρ inc Y n, (ρ g ^ v.prime ^ (n + 1 - k)) z = z := fun z hz => by
    rw [hpow _ z (hY hz), ← map_pow]
    exact (mem_base.1 (hle hz)).2 _ (by rw [map_pow]; exact hP.pow_mem hk)
  exact (le_card_cycles_RG hP.hk hk (hP.goodT hk)).trans
    (le_dispRank_fixed (Y := H) hH (acts_zp hB) hp
      (fun i z hz => hB.nrm_of_disp (ax_mem i n) ((mem_zp_iff.1 hz).2 i)) hne
      (fun d => ρ (inc (Tor.emb v d))) (fun d => (Tw.tor hT d).zp hB) hRs
      (hg.zp hB) (hh.zp hB) hts (hP.orderOf_rr hk) htr (hP.not_mem hk))

end

end LayerPart.AB
