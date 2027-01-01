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

public import TernaryKernel.Abelian.Seed
public import TernaryKernel.Abelian.Twist

/-!
# Lemma 15 in a representation of a group containing `SL₃(ℚ_v)`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.AB

open TernaryKernel Module Finset

noncomputable section

variable {v : Place} {F V A : Type*} [Field F] [AddCommGroup V] [Module F V] [Group A]

theorem rr_of_mem {N : ℕ} {d : Tor v} (h : Tor.emb v d ∈ Cg v N) : Tor.rr v N d = 1 := by
  rw [Tor.rr_apply, (Tor.rd_eq_one_iff _ _).2 h]; simp [ratio]

theorem dp2_sc_sub {N : ℕ} {d : Tor v} (h : Tor.emb v d ∈ Cg v N) {x : Kv v × Kv v}
    (hx : Dp2 0 x) : Dp2 N (sc d.r x - x) := by
  have := dp2_r_sub (t := d) (t' := 1) (by rw [rr_of_mem h, map_one]) hx
  rwa [Tor.r_one, sc_one] at this

theorem Acts.mono {Zs Zs' : Submodule F V} {T : Kv v × Kv v → End F V} {N : ℕ}
    (h : Acts Zs T N) (hle : Zs' ≤ Zs) (hm : ∀ x, Dp2 0 x → ∀ z ∈ Zs', T x z ∈ Zs') :
    Acts Zs' T N := ⟨hm, h.add, fun x hx z hz => h.fix x hx z (hle hz)⟩

variable (ρ : Representation F A V) (inc : G3 v →* A)

/-- The restriction to `SL₃(ℚ_v)`. -/
abbrev locR : Representation F (G3 v) V := ρ.comp inc

/-- `g` preserves `Y` and acts on `SL₃(ℚ_v)` by conjugation as the torus element `d`. -/
structure Tw (Y : Submodule F V) (g : A) (d : Tor v) : Prop where
  mem : ∀ z ∈ Y, ρ g z ∈ Y
  comm : ∀ k : G3 v, (∀ d' : Tor v, Commute (Tor.emb v d') k) → Commute g (inc k)
  twist : ∀ x, g * inc (un x) = inc (un (sc d.r x)) * g

/-- `g` preserves `Y` and acts on `SL₃(ℚ_v)` by conjugation as the half-turn. -/
structure TwS (Y : Submodule F V) (g : A) : Prop where
  mem : ∀ z ∈ Y, ρ g z ∈ Y
  tor : ∀ d : Tor v, g * inc (Tor.emb v d) = inc (Tor.emb v d.sw) * g
  twist : ∀ x, g * inc (un x) = inc (un (swp x)) * g

/-- The vectors of `Y` fixed by the unipotent group and the torus at depth `N`. -/
def base (Y : Submodule F V) (N : ℕ) : Submodule F V :=
  Y ⊓ fixU (locR ρ inc) N ⊓
    fixAll (fun d : Tor v => ρ (inc (Tor.emb v d))) fun d => Tor.emb v d ∈ Cg v N

/-- The vectors of `base` that are pure along both axes. -/
def zp (Y : Submodule F V) (n : ℕ) : Submodule F V :=
  disp (unT (locR ρ inc)) (disp (unT (locR ρ inc)) (base ρ inc Y (n + 1)) (ax1 v n)) (ax2 v n)

variable {ρ inc} {Y : Submodule F V} {n N : ℕ} {g : A} {d : Tor v} {z : V}

theorem mem_base : z ∈ base ρ inc Y N ↔ (z ∈ Y ∧ z ∈ fixU (locR ρ inc) N) ∧
    ∀ d : Tor v, Tor.emb v d ∈ Cg v N → ρ (inc (Tor.emb v d)) z = z := by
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

theorem sw_sw (d : Tor v) : d.sw.sw = d :=
  Tor.ext' (funext fun i => by fin_cases i <;> rfl)

theorem sw_sw_t {k m : ℕ} {τ σ : Tor v} (hP : GPair k m τ σ) : τ * τ.sw = 1 := by
  have hd := τ.ent_det
  rw [hP.t0, one_mul] at hd
  refine Tor.ext' (funext fun i => ?_)
  change τ.ent i * τ.sw.ent i = 1
  fin_cases i
  · change τ.ent 0 * τ.ent 0 = 1; rw [hP.t0, one_mul]
  · exact hd
  · change τ.ent 2 * τ.ent 1 = 1; rw [mul_comm]; exact hd

theorem TwS.mem_base' (h : TwS ρ inc Y g) (hz : z ∈ base ρ inc Y N) :
    ρ g z ∈ base ρ inc Y N := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_base.1 hz
  refine mem_base.2 ⟨⟨h.mem z h1, mem_fixU.2 fun x hx => ?_⟩, fun d' hd' => ?_⟩
  · change ρ (inc (un x)) (ρ g z) = _
    rw [← swp_swp x, ← rep_swap ρ (h.twist _)]
    exact congrArg _ (mem_fixU.1 h2 _ hx.swp)
  · rw [← sw_sw d', ← rep_swap ρ (h.tor _), h3 _ (Tor.sw_mem hd')]

theorem dp2_neg_one : Dp2 0 ((-1, -1) : Kv v × Kv v) :=
  ⟨Dp.zero_iff.2 (neg_mem (one_mem _)), Dp.zero_iff.2 (neg_mem (one_mem _))⟩

theorem ax1_mem0 (n : ℕ) : Dp2 0 (ax1 v n) := (ax1_mem n).mono (Nat.zero_le _)
theorem ax2_mem0 (n : ℕ) : Dp2 0 (ax2 v n) := (ax2_mem n).mono (Nat.zero_le _)

section
variable (hB : Acts (base ρ inc Y (n + 1)) (unT (locR ρ inc)) (n + 1))
include hB

theorem acts_mid : Acts (disp (unT (locR ρ inc)) (base ρ inc Y (n + 1)) (ax1 v n))
    (unT (locR ρ inc)) (n + 1) :=
  hB.mono (disp_le hB (ax1_mem0 n)) fun x hx _ hz => disp_comm (hB.mem x hx) (hB.comm x _) hz

theorem zp_le : zp ρ inc Y n ≤ base ρ inc Y (n + 1) :=
  (disp_le (acts_mid hB) (ax2_mem0 n)).trans (disp_le hB (ax1_mem0 n))

theorem acts_zp : Acts (zp ρ inc Y n) (unT (locR ρ inc)) (n + 1) :=
  (acts_mid hB).mono (disp_le (acts_mid hB) (ax2_mem0 n)) fun x hx _ hz =>
    disp_comm ((acts_mid hB).mem x hx) (hB.comm x _) hz

theorem Tw.zp (h : Tw ρ inc Y g d) : Twists (zp ρ inc Y n) (unT (locR ρ inc)) (ρ g) d.r := by
  have h1 : Twists (disp (unT (locR ρ inc)) (base ρ inc Y (n + 1)) (ax1 v n))
      (unT (locR ρ inc)) (ρ g) d.r :=
    ⟨fun _ hw => hB.disp_twist (ax1_mem0 n) (h.twBase) (exists_nsmul_ax1 d.r_mem) hw,
      fun x z => rep_swap ρ (h.twist x) z⟩
  exact ⟨fun _ hz => (acts_mid hB).disp_twist (ax2_mem0 n) h1 (exists_nsmul_ax2 d.r_mem) hz,
    fun x z => rep_swap ρ (h.twist x) z⟩

theorem IsSeed.mem_zp (hp : (v.prime : F) ≠ 0) (h : IsSeed (locR ρ inc) n z)
    (hz : z ∈ base ρ inc Y (n + 1)) : z ∈ zp ρ inc Y n :=
  (acts_mid hB).disp_of_nrm hp (ax2_mem0 n) (hB.disp_of_nrm hp (ax1_mem0 n) hz h.one) h.two

theorem nrm1_of_zp (hz : z ∈ zp ρ inc Y n) :
    nrm (unT (locR ρ inc) (ax1 v n)) v.prime z = 0 :=
  hB.nrm_of_disp (ax1_mem n) (disp_le (acts_mid hB) (ax2_mem0 n) hz)

theorem nrm2_of_zp (hz : z ∈ zp ρ inc Y n) :
    nrm (unT (locR ρ inc) (ax2 v n)) v.prime z = 0 :=
  (acts_mid hB).nrm_of_disp (ax2_mem n) hz

omit hB in
theorem swp_nsmul (k : ℕ) (x : Kv v × Kv v) : swp (k • x) = k • swp x := by
  refine Prod.ext ?_ ?_ <;> simp [swp]

omit hB in
theorem swp_ax (n : ℕ) : swp (ax1 v n) = sc (-1, -1) (ax2 v n) ∧
    swp (ax2 v n) = sc (-1, -1) (ax1 v n) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> simp [swp, sc, ax1, ax2]

theorem TwS.nrm_sw (hp : (v.prime : F) ≠ 0) (h : TwS ρ inc Y g) (hb : z ∈ base ρ inc Y (n + 1))
    {x y : Kv v × Kv v} {k : ℕ} (hx : Dp2 n x) (hy : Dp2 n y)
    (hk : Dp2 (n + 1) (swp x - k • y)) (h0 : nrm (unT (locR ρ inc) x) v.prime z = 0) :
    nrm (unT (locR ρ inc) y) v.prime (ρ g z) = 0 := by
  have hx0 := hx.mono (Nat.zero_le n)
  have hy0 := (hy.mono (Nat.zero_le n)).swp
  have hk' : Dp2 (n + 1) (x - k • swp y) := by
    have := hk.swp
    rwa [swp_sub, swp_swp, swp_nsmul] at this
  have h0' : nrm (unT (locR ρ inc) (swp y)) v.prime z = 0 :=
    nrm_transfer (hB.mem x hx0) (fun _ hw => hB.pow_p hy.swp hw)
      (fun w hw => by rw [hB.congr hk' hw, hB.pow _ k hw]) (hB.mem _ hy0) hb h0 hp
  rw [nrm_intertwine (U' := unT (locR ρ inc) (swp y)) (fun w => by
    conv_lhs => rw [← swp_swp y]
    exact (rep_swap ρ (h.twist _) w).symm), h0', map_zero]

theorem TwS.zp (hp : (v.prime : F) ≠ 0) (h : TwS ρ inc Y g) (hz : z ∈ zp ρ inc Y n) :
    ρ g z ∈ zp ρ inc Y n := by
  have hb := zp_le hB hz
  obtain ⟨k1, hk1⟩ := exists_nsmul_ax2 (n := n) (dp2_neg_one (v := v))
  obtain ⟨k2, hk2⟩ := exists_nsmul_ax1 (n := n) (dp2_neg_one (v := v))
  rw [← (swp_ax n).1] at hk1
  rw [← (swp_ax n).2] at hk2
  exact (acts_mid hB).disp_of_nrm hp (ax2_mem0 n)
    (hB.disp_of_nrm hp (ax1_mem0 n) (h.mem_base' hb)
      (h.nrm_sw hB hp hb (ax2_mem n) (ax1_mem n) hk2 (nrm2_of_zp hB hz)))
    (h.nrm_sw hB hp hb (ax1_mem n) (ax2_mem n) hk1 (nrm1_of_zp hB hz))

theorem zp_le_aug (hn : 1 ≤ n) {H : Subgroup A} (hH : ∀ k ∈ Cg v 1, inc k ∈ H) :
    zp ρ inc Y n ≤ aug ρ H Y := by
  refine (disp_le (acts_mid hB) (ax2_mem0 n)).trans ?_
  rintro _ ⟨w, hw, rfl⟩
  exact sub_mem_aug (hH _ (un_mem_Cg.2 ((ax1_mem n).mono hn))) (base_le hw)

end

theorem Tw.tor (hY : ∀ d : Tor v, ∀ z ∈ Y, ρ (inc (Tor.emb v d)) z ∈ Y) (d : Tor v) :
    Tw ρ inc Y (inc (Tor.emb v d)) d :=
  ⟨hY d, fun _ hk => (hk d).map inc, fun x => by rw [← map_mul, ← map_mul, d.emb_mul_un]⟩

/-- **Lemma 15.** -/
theorem le_qRank_aug [FiniteDimensional F Y] (hp : (v.prime : F) ≠ 0)
    (hU : ∀ x, Dp2 0 x → ∀ z ∈ Y, ρ (inc (un x)) z ∈ Y)
    (hT : ∀ d : Tor v, ∀ z ∈ Y, ρ (inc (Tor.emb v d)) z ∈ Y)
    {H : Submodule F V} (hHY : H ≤ Y) (hH : zp ρ inc Y n ≤ H) (hne : zp ρ inc Y n ≠ ⊥)
    {k m : ℕ} (hk : k < n + 1) (hm : m ≤ n + 1) {τ σ : Tor v} (hP : GPair k m τ σ) {g h c : A}
    (hg : Tw ρ inc Y g τ) (hh : Tw ρ inc Y h σ) (hc : TwS ρ inc Y c)
    (hgτ : ∀ z ∈ Y, ρ g z = ρ (inc (Tor.emb v τ)) z) :
    v.prime ^ (n + 1) ≤ 128 * qRank H (ρ g) (ρ h) (ρ c) := by
  have hB := acts_base (N := n + 1) hU
  have hle := zp_le hB
  have hY := hle.trans base_le
  have hpow : ∀ i, ∀ z ∈ Y, (ρ g ^ i) z = ρ (inc (Tor.emb v τ ^ i)) z := fun i z hz => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', End.mul_apply, ih, hgτ _ (by rw [← map_pow]; exact hT _ z hz), ← rep_mul,
        ← map_mul, ← pow_succ']
  have : FiniteDimensional F H := Submodule.finiteDimensional_of_le hHY
  have hRs : ∀ d : Tor v, ∀ z ∈ zp ρ inc Y n, ∃ z' ∈ zp ρ inc Y n,
      ρ (inc (Tor.emb v d)) z' = z := fun d z hz =>
    ⟨_, ((Tw.tor hT d⁻¹).zp hB).mem z hz, by rw [map_inv, map_inv, ρ.self_inv_apply]⟩
  have hts : ∀ z ∈ zp ρ inc Y n, ρ h (ρ g z) = ρ g (ρ h z) := fun z hz => by
    rw [hgτ z (hY hz), hgτ _ (hh.mem z (hY hz))]
    exact rep_comm ρ (hh.comm _ fun d => isDiag_commute d.isDiag τ.isDiag) z
  have htc : ∀ z ∈ zp ρ inc Y n, ρ g (ρ c (ρ g z)) = ρ c z := fun z hz => by
    rw [hgτ z (hY hz), hgτ _ (hc.mem _ (hT _ z (hY hz))), rep_swap ρ (hc.tor τ), ← rep_mul,
      ← map_mul, ← map_mul, sw_sw_t hP, map_one, map_one, map_one]
    rfl
  have htr : ∀ z ∈ zp ρ inc Y n, (ρ g ^ v.prime ^ (n + 1 - k)) z = z := fun z hz => by
    rw [hpow _ z (hY hz), ← map_pow]
    exact (mem_base.1 (hle hz)).2 _ (by rw [map_pow]; exact hP.pow_mem hk)
  exact le_qRank_fixed (Y := H) hH (acts_zp hB) hp
    (fun z hz => nrm1_of_zp hB hz) (fun z hz => nrm2_of_zp hB hz) hne
    (fun d => ρ (inc (Tor.emb v d))) (fun d => (Tw.tor hT d).zp hB) hRs hP hk hm
    (hg.zp hB) (hh.zp hB) (fun z hz => hc.zp hB hp hz) (fun x z => rep_swap ρ (hc.twist x) z)
    hts htc htr

end

end LayerLib.AB
