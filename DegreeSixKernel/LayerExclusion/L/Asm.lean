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
public import DegreeSixKernel.LayerExclusion.L.Amb
public import DegreeSixKernel.LayerExclusion.L.Induce
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Assembly of windows at sites. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

variable {Z : Setup}

/-! ## Numerical assembly -/

/-- The budget for windows of scale `n`. -/
def bd (c₀ p n : ℕ) : ℕ := c₀ * (p ^ (3 * n)) ^ 108

theorem le_bd {c₀ p n k a : ℕ} (hp : 1 ≤ p) (hk : k ≤ 9 * n)
    (h : a ≤ c₀ * (p ^ k) ^ 36) : a ≤ bd c₀ p n := by
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hp (by omega)

/-- From `R ≤ m k` to `b ^ k ≤ exp (-(-log b / m) R)` for `0 < b ≤ 1`. -/
theorem pow_le_exp {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {R m k : ℕ} (hm : 0 < m) (h : R ≤ m * k) :
    b ^ k ≤ Real.exp (-(-Real.log b / m) * R) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb, Real.exp_le_exp, neg_div, neg_neg,
    div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonpos_left ?_ (Real.log_nonpos hb.le hb1)
  rw [div_le_iff₀' (by exact_mod_cast hm)]
  exact_mod_cast h

/-- A window of scale `n` with `|img| ≤ bd` and `|ker| ≤ b ^ bd`. -/
def RawWin {Γ : Type} [Group Γ] (p c₀ b : ℕ) (r : ℝ) (good : Set Γ) (n : ℕ) : Prop :=
  ∃ W : Window Γ, Nat.card W.img ≤ bd c₀ p n ∧ Nat.card W.q.ker ≤ b ^ bd c₀ p n ∧
    ∀ g ∈ good, ∃ (s : Γ) (k : ℕ), Commute (cm (W.pr g) W.c) (W.pr s) ∧ p ^ (3 * n) ≤ 16 * k ∧
      (Nat.card (commSet W.q W.c (W.q (W.pr g)) (W.q (W.pr s))) : ℝ) ≤ r ^ k * Nat.card W.q.ker

theorem windows_aux {Γ : Type} [Group Γ] {good : Set Γ} {p : ℕ} (hp : 2 ≤ p) (c₀ b d : ℕ)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (h : ∀ n, 1 ≤ n → ∃ W : Window Γ,
      Nat.card W.img ≤ c₀ * (p ^ (3 * n)) ^ d ∧ Nat.card W.q.ker ≤ b ^ (c₀ * (p ^ (3 * n)) ^ d) ∧
      ∀ g ∈ good, ∃ (s : Γ) (k : ℕ), Commute (cm (W.pr g) W.c) (W.pr s) ∧ p ^ (3 * n) ≤ 16 * k ∧
        (Nat.card (commSet W.q W.c (W.q (W.pr g)) (W.q (W.pr s))) : ℝ) ≤
          r ^ k * Nat.card W.q.ker) :
    Windows p (((c₀ : ℝ) + 1) * (Real.log b + 1 + 1)) (-Real.log r / (16 : ℕ)) d good := by
  intro n hn
  obtain ⟨W, hP, hB, hcat⟩ := h n hn
  set M : ℝ := (c₀ : ℝ) + 1 with hM
  set L : ℝ := Real.log b + 1 with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith [Real.log_natCast_nonneg b]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  set R : ℝ := ((p : ℝ) ^ (3 * n)) ^ d with hRdef
  have hR : 1 ≤ R := one_le_pow₀ (one_le_pow₀ hp1.le)
  have hT : ((c₀ * (p ^ (3 * n)) ^ d : ℕ) : ℝ) ≤ M * R := by
    have : ((c₀ * (p ^ (3 * n)) ^ d : ℕ) : ℝ) = (c₀ : ℝ) * R := by simp only [R]; push_cast; ring
    rw [this, hM]; nlinarith
  have hMR : 0 ≤ M * R := by positivity
  have hP' : (Nat.card W.img : ℝ) ≤ M * R := le_trans (by exact_mod_cast hP) hT
  rw [mul_right_comm]
  refine ⟨W, hP'.trans (by nlinarith), ?_, fun g hg => ?_⟩
  · have hP0 : (0 : ℝ) < Nat.card W.img := by exact_mod_cast Nat.card_pos
    have hB0 : (0 : ℝ) < Nat.card W.q.ker := by exact_mod_cast Nat.card_pos
    have hQ0 : (0 : ℝ) < Nat.card W.pr.range := by exact_mod_cast Nat.card_pos
    have l0 := Real.log_le_log hQ0 (show (Nat.card W.pr.range : ℝ) ≤
      Nat.card W.img * Nat.card W.q.ker by exact_mod_cast W.card_range_le)
    rw [Real.log_mul hP0.ne' hB0.ne'] at l0
    have l1 : Real.log (Nat.card W.img) ≤ M * R :=
      (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
    have l2 : Real.log (Nat.card W.q.ker) ≤ M * R * L := by
      have hB' : (Nat.card W.q.ker : ℝ) ≤ (b : ℝ) ^ (c₀ * (p ^ (3 * n)) ^ d) := by exact_mod_cast hB
      refine (Real.log_le_log hB0 hB').trans ?_
      rw [Real.log_pow]
      exact mul_le_mul hT (by rw [hL]; linarith) (Real.log_natCast_nonneg b) hMR
    nlinarith
  · obtain ⟨s, k, hs, hk, hle⟩ := hcat g hg
    refine ⟨s, hs, hle.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
    have := pow_le_exp hr hr1.le (m := 16) (by norm_num) hk
    rwa [Nat.cast_pow] at this

/-! ## Windows over `Amb` -/

namespace Ctx
variable (W : Ctx Z)

/-- Continuous quotients of `Δc` are quotients of `Γ ∩ c(Γ)`. -/
theorem exists_gA_eq {Q : Type} [Group Q] (f : W.Amb →* Q) {U : Subgroup W.X.E}
    (hU : IsOpen (U : Set W.X.E)) (hker : ∀ e : W.Δc, (e : W.X.E) ∈ U → f (W.inlA e) = 1)
    (e : W.Δc) : ∃ g : W.Γc, f (W.gA g) = f (W.inlA e) := by
  have hd : (e : W.X.E) ∈ closure (Set.range W.X.ofG) :=
    W.api.dense ((W.mem_Kn_iff (n := lev1)).2 e.2.1)
  have hO : IsOpen {x : W.X.E | (e : W.X.E)⁻¹ * x ∈ U ⊓ W.Δc} :=
    (hU.inter W.isOpen_Δc).preimage (by fun_prop)
  obtain ⟨_, hc, g, rfl⟩ := mem_closure_iff.1 hd _ hO (by simp)
  have hg : g ∈ W.Γc := by
    have := mul_mem e.2 hc.2
    rwa [mul_inv_cancel_left] at this
  have := hker (e⁻¹ * W.gΔ ⟨g, hg⟩) hc.1
  rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at this
  exact ⟨⟨g, hg⟩, this.symm⟩

/-- A window from a continuous finite quotient of `Amb`. -/
def win {Q : Type} [Group Q] [Finite Q] (f : W.Amb →* Q) {U : Subgroup W.X.E}
    (hU : IsOpen (U : Set W.X.E)) (hker : ∀ e : W.Δc, (e : W.X.E) ∈ U → f (W.inlA e) = 1)
    (B : Subgroup Q) [B.Normal] (hB : B ≤ (f.comp W.inlA).range) : Window W.Γc where
  Q := Q
  P := Q ⧸ B
  pr := f.comp W.gA
  q := QuotientGroup.mk' B
  c := f W.cAmb
  ker_le x hx := by
    rw [QuotientGroup.ker_mk'] at hx
    obtain ⟨e, rfl⟩ := hB hx
    exact W.exists_gA_eq f hU hker e

/-- A lift of an element of `Bc`. -/
def liftB (b : W.Bc) : W.Δc := ⟨Function.surjInv W.qc_surj b, by
  rw [Subgroup.mem_comap, ← π_qc, Function.surjInv_eq W.qc_surj]; exact b.2⟩

theorem qc_liftB (b : W.Bc) : W.qc (W.liftB b) = b := Function.surjInv_eq W.qc_surj _

end Ctx

namespace Gd
variable {W : Ctx Z} {m : Lev} {S : Site W m} {g : Z.Gamma} (D : Gd S g)

theorem coe_t : (D.t : Z.G) = g * (Inv.cG W.I g)⁻¹ :=
  Subtype.ext (Units.ext (D.ht.trans (Inv.val_t W.I g).symm))

include D in
theorem mem_g : g ∈ W.Γc := W.mem_Γc (by
  have : Inv.cG W.I g = (D.t⁻¹ * g : Z.Gamma) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, D.coe_t]; group
  rw [this]; exact (D.t⁻¹ * g).2)

theorem mem_ε : D.ε ∈ W.Γc := W.mem_Γc (by rw [Inv.cG_of_commute W.I D.fix]; exact D.ε.2)

theorem mem_t : D.t ∈ W.Γc := W.mem_Γc (by
  have : Inv.cG W.I D.t = (D.t⁻¹ : Z.Gamma) := by
    rw [Subgroup.coe_inv, D.coe_t, map_mul, map_inv, Inv.cG_cG]; group
  rw [this]; exact (D.t⁻¹).2)

/-- `g` in `Γ ∩ c(Γ)`. -/
def g' : W.Γc := ⟨g, D.mem_g⟩
/-- `ε` in `Γ ∩ c(Γ)`. -/
def ε' : W.Γc := ⟨D.ε, D.mem_ε⟩
/-- `t` in `Γ ∩ c(Γ)`. -/
def t' : W.Γc := ⟨D.t, D.mem_t⟩

theorem cm_gA : cm (W.gA D.g') W.cAmb = W.gA D.t' := Subtype.ext D.cm_eqE

theorem comm_gA : Commute (W.gA D.t') (W.gA D.ε') := Subtype.ext D.commE.eq

theorem θT_t : W.θT (W.gA D.t') = Tw.inl (W.gc D.t) := rfl
theorem θT_ε : W.θT (W.gA D.ε') = Tw.inl (W.gc D.ε) := rfl

theorem cA_t : W.cA (W.X.θ (W.gam D.t)) = (W.X.θ (W.gam D.t))⁻¹ := by
  change W.cA (W.X.θ (W.X.ι D.t)) = (W.X.θ (W.X.ι D.t))⁻¹
  rw [W.cA_ι, ← map_inv, ← map_inv, D.coe_t, map_mul, map_inv, Inv.cG_cG]; group

theorem out_mem_sym : W.out S.v (W.X.θ (W.gam D.t)) ∈ W.sym (W.K S.lv) :=
  ⟨D.out_mem.1, show W.cA _ ∈ W.K S.lv by
    rw [W.cA_out, D.cA_t, map_inv]; exact inv_mem D.out_mem.1⟩

/-- The part of `t` outside `v`. -/
abbrev o : W.Ec := W.spl.sg (W.out S.v (W.X.θ (W.gam D.t)))

theorem gc_t : W.gc D.t = S.sL D.G.F (Tor.emb S.v D.G.τ) * D.o := by
  rw [D.sg, S.sg_split D.G.F D.mem, D.G.cmp_t]

theorem gc_t_pow (k : ℕ) :
    W.gc D.t ^ k = S.sL D.G.F (Tor.emb S.v (D.G.τ ^ k)) * D.o ^ k := by
  have hc : Commute (S.sL D.G.F (Tor.emb S.v D.G.τ)) D.o :=
    D.G.F.commute_lift _ (W.spl.π_sg _) (by rw [o, W.spl.π_sg, W.comp_out])
  rw [D.gc_t, hc.mul_pow, map_pow, S.sL_pow _ D.G.τ.emb_mem]

theorem cmp_gc_t : D.G.F.cmp W (W.π (W.gc D.t)) = Tor.emb S.v D.G.τ := D.G.cmp_t
theorem cmp_gc_ε : D.G.F.cmp W (W.π (W.gc D.ε)) = Tor.emb S.v D.G.σ := D.G.cmp_ε

end Gd

namespace Site
variable {W : Ctx Z} {m : Lev} (S : Site W m)

/-- The good elements inside `Γ ∩ c(Γ)`. -/
def good' : Set W.Γc := Subtype.val ⁻¹' S.good

/-- A window of scale `n` from a quotient of `Amb` in which the preimage of `VL k` maps
into `B`. -/
theorem rawWin {Q : Type} [Group Q] [Finite Q] (f : W.Amb →* Q) {U : Subgroup W.X.E}
    (hU : IsOpen (U : Set W.X.E)) (hker : ∀ e : W.Δc, (e : W.X.E) ∈ U → f (W.inlA e) = 1)
    (B : Subgroup Q) [B.Normal] (hB : B ≤ (f.comp W.inlA).range)
    {c₀ b n k : ℕ} {r : ℝ} {T : Finset W.Bc} (hb : 0 < b) (hk : k ≤ 9 * n)
    (hT : T.card ≤ c₀ * (S.v.prime ^ k) ^ 36)
    (hcov : ∀ x : W.Bc, ∃ t ∈ T, ((t⁻¹ * x : W.Bc) : W.Ec) ∈ S.VL k)
    (hV : ∀ e : W.Δc, W.qc e ∈ S.VL k → f (W.inlA e) ∈ B)
    (hcard : Nat.card B ≤ b ^ T.card)
    (h : ∀ (g : Z.Gamma) (D : Gd S g), ∃ j : ℕ, S.v.prime ^ (3 * n) ≤ 16 * j ∧
      (Nat.card (commSet (QuotientGroup.mk' B) (f W.cAmb)
        (QuotientGroup.mk' B (f (W.gA D.g'))) (QuotientGroup.mk' B (f (W.gA D.ε')))) : ℝ) ≤
        r ^ j * Nat.card B) :
    RawWin S.v.prime c₀ b r S.good' n := by
  have hbd := le_bd (prime_prime S.v).pos hk hT
  have hkerB : Nat.card (W.win f hU hker B hB).q.ker = Nat.card B := by
    change Nat.card (QuotientGroup.mk' B).ker = _
    rw [QuotientGroup.ker_mk']
  refine ⟨W.win f hU hker B hB, ?_, ?_, fun g hg => ?_⟩
  · refine le_trans ?_ hbd
    rw [← Nat.card_eq_finsetCard]
    have hmem : ∀ t : T, QuotientGroup.mk' B (f (W.inlA (W.liftB t.1))) ∈
        (W.win f hU hker B hB).img := fun t => by
      obtain ⟨g, hg⟩ := W.exists_gA_eq f hU hker (W.liftB t.1)
      exact ⟨g, congrArg (QuotientGroup.mk' B) hg⟩
    refine Nat.card_le_card_of_surjective (fun t : T => ⟨_, hmem t⟩) ?_
    rintro ⟨_, g, rfl⟩
    obtain ⟨t, ht, hc⟩ := hcov ⟨W.qc (W.gΔ g), (W.gΔ g).2⟩
    refine ⟨⟨t, ht⟩, Subtype.ext (QuotientGroup.eq.2 ?_)⟩
    change (f (W.inlA (W.liftB t)))⁻¹ * f (W.inlA (W.gΔ g)) ∈ B
    rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
    refine hV _ ?_
    rwa [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, W.qc_liftB]
  · rw [hkerB]
    exact hcard.trans (Nat.pow_le_pow_right hb hbd)
  · obtain ⟨D⟩ := S.exists_gd hg
    obtain ⟨j, hj, hle⟩ := h g D
    refine ⟨D.ε', j, ?_, hj, by rw [hkerB]; exact hle⟩
    change Commute (cm (f (W.gA D.g')) (f W.cAmb)) (f (W.gA D.ε'))
    rw [← map_cm, D.cm_gA]; exact D.comm_gA.map f

end Site

/-- Windows at every allowed site contradict the criterion. -/
theorem Ctx.false_of_sites (W : Ctx Z) {N : Subgroup W.X.E} (hN : W.X.IsLayer N)
    (hc : ¬ W.X.Central N) (m : Lev) (excl : Finset ℕ) (c₀ b : ℕ) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1)
    (h : ∀ v (hv : (W.datum hN hc m excl).Allowed W.I v), ∀ n, 1 ≤ n →
      RawWin v.prime c₀ b r (W.site hN hc m excl hv).good' n) : False := by
  have hlog : Real.log r < 0 := Real.log_neg hr hr1
  refine false_of_windows (noCover_sub (W.sup (W.datum hN hc m excl)) W.Γc fun v hv g hg => ?_)
    (C := ((c₀ : ℝ) + 1) * (Real.log b + 1 + 1)) (c := -Real.log r / (16 : ℕ)) (d := 108)
    (by have := Real.log_natCast_nonneg b; positivity) (div_pos (by linarith) (by norm_num))
    fun v hv => ⟨(prime_prime v).two_le, windows_aux (prime_prime v).two_le c₀ b 108 hr hr1 (h v hv)⟩
  obtain ⟨D⟩ := (W.site hN hc m excl hv).exists_gd hg
  exact D.mem_g

end

end LayerExclusion.L
end
