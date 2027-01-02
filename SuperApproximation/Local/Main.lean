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

public import SuperApproximation.Multiscale.SmallDeg
public import SuperApproximation.Gluing.Round
public import SuperApproximation.Gluing.Pick
public import SuperApproximation.Gluing.LocalInterfaceGiven
public import SuperApproximation.Local.Fill
public import SuperApproximation.Local.Generate

/-!
# The local construction
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Lc

open Finset
open SuperApproximation (gen)
open Shared (PMat Model ball gens)
open Calculus (Dp LieLat sc sc_sc sc_zero sc_add sc_sub sc_neg sc_sum sc_neg_sc sc_sc_neg sc_zsmul dp_sc Sys DvdPow ball_one ball_of_mem ball_mono ball_le ball_mul ball_inv ball_ball ball_conj)
open Calculus.LieLat (F_le F_trans F_symm F_of_sub sc_mem' Gen GenMod brSum adSum Fam)
open Calculus.Ad
open Calculus.Ad.Comp
open Calculus.Ad.Cfg
open Real (exp log)
open Classical

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

/-- The numerical constants of the local construction. -/
structure LNum (Q : LP) (s c R : ℝ) (k : ℕ) where
  /-- The rate of the loss of weight in one selection. -/
  α : ℝ
  α_pos : 0 < α
  hα : 2 * ((Q.s + Q.D + 1) * α) = 1
  hnb : ((Q.D ^ 2 : ℕ) : ℝ) * ((Q.na + 1) * (2 * R)) + s * α ≤ s * (Q.nb * α)
  hk : s * α ≤ c / 2 * (k - 3) / 2

theorem exists_lnum (D s' : ℕ) {s c R : ℝ} (hs : 0 < s) (hc : 0 < c) (hR : 0 < R) :
    ∃ (α : ℝ) (nb sl : ℕ), 0 < α ∧ 2 * ((s' + D + 1) * α) = 1 ∧ 0 < nb ∧
      ((D ^ 2 : ℕ) : ℝ) * (((2 * D + 4 : ℕ) + 1) * (2 * R)) + s * α ≤ s * (nb * α) ∧
      ∀ k : ℕ, sl ≤ k → s * α ≤ c / 2 * (k - 3) / 2 := by
  obtain ⟨α, hα, hα'⟩ : ∃ α : ℝ, 0 < α ∧ 2 * ((s' + D + 1) * α) = 1 :=
    ⟨1 / (2 * (s' + D + 1)), by positivity, by field_simp⟩
  obtain ⟨nb, hnb0, hnb⟩ := Shared.exists_nat_ge_div
    (((D ^ 2 : ℕ) : ℝ) * (((2 * D + 4 : ℕ) + 1) * (2 * R)) + s * α) (mul_pos hs hα)
  obtain ⟨sl, -, hsl⟩ := Shared.exists_nat_ge_div (s * α) (show 0 < c / 4 by positivity)
  refine ⟨α, nb, sl + 3, hα, hα', hnb0, hnb.trans_eq (by ring), fun k hk => ?_⟩
  have : (sl : ℝ) + 3 ≤ k := by exact_mod_cast hk
  have := mul_le_mul_of_nonneg_left (show (sl : ℝ) ≤ k - 3 by linarith)
    (show 0 ≤ c / 4 by positivity)
  linarith

/-- The inequalities between the rates, at weight `w`. -/
theorem lnum_at {Q : LP} {s c R : ℝ} {k : ℕ} (V : LNum Q s c R k) (hs : 0 < s) (hc : 0 < c)
    {w w' C₀ card : ℝ} (hw : 0 < w) (hw' : w / 2 ≤ w') (hC : C₀ < s * V.α / 4 * w)
    (hcard : card ≤ s * V.α / 4 * w) :
    C₀ + card + s * V.α / 4 * w < s * ((1 : ℕ) * (V.α * w)) ∧
    C₀ + card + (s * V.α / 4 * w + s * V.α / 4 * w +
      ((Q.D ^ 2 : ℕ) : ℝ) * ((Q.na + 1) * (2 * (R * w)))) < s * (Q.nb * (V.α * w)) ∧
    c / 2 * (k + 3) * w' + C₀ + s * V.α / 4 * w ≤ c * (k * w') := by
  have hμ : 0 < s * V.α * w := mul_pos (mul_pos hs V.α_pos) hw
  have h1 := mul_le_mul_of_nonneg_right V.hnb hw.le
  have h2 := mul_le_mul_of_nonneg_right V.hk hw.le
  have h3 : 0 ≤ c / 2 * (k - 3) := by
    have := mul_pos hs V.α_pos; linarith [V.hk]
  have h4 := mul_le_mul_of_nonneg_left hw' h3
  refine ⟨?_, ?_, ?_⟩
  · push_cast; linarith
  · linarith
  · linarith

/-- The exact sums with a fixed loss. -/
def summer' {X : Cfg M} {N k : ℕ} (w : Calculus.SumWord N k)
    (ha : ∀ i : X.I, (w.a₀ : ℤ) ≤ dp X.na i) (hm : ∀ i : X.I, (mf i : ℤ) ≤ k * dp X.na i)
    {κ : ℕ} (hd : ∀ i : X.I, DvdPow (_root_.Calculus.Ad.Cfg.pr i) w.D κ) : X.S.Summer N :=
  { w.summer X.S ha (fun i => by simpa [Comp.lat] using hm i) with
    κ := fun _ => κ
    dvd := hd }

/-- The conclusion of the generator of progressions. -/
def GenAt (M : Model q₀ d Ω) (n₂ n₃ k ng nb : ℕ) (δ ρ L₀ : ℝ) : Prop :=
  ∀ {X : Cfg M} (C : Finset X.I) (A : Finset (gen Ω)) (ξ : Sc X),
    Thin C → L₀ ≤ wt C →
    (∀ i ∈ C, ∀ g ∈ A, (cp i).Loc (ξ i g) ∧ Dp X.c (ξ i g)) →
    Many C A ξ (k + 1) (δ * (k + 3) * wt C) →
    ∃ C' ⊆ C, ρ * wt C ≤ wt C' ∧ Nonempty (Prog A ξ n₂ n₃ ng nb C')

/-- The local construction for one factor and one set. -/
theorem core {X : Cfg M} {f : Fin M.𝔤.r} (P : CPoly f) {Q : LP} (Nc : NC M) {R : ℝ}
    {k n₃ Qc κ N : ℕ} (V : LNum Q Nc.s Nc.c R k) (hR : 0 < R) (hnb : 0 < Q.nb) (hk : 1 ≤ k)
    (hQc : R ≤ Qc * (Nc.s * V.α / 4)) {ρ L₀ : ℝ} (hρ : 0 < ρ)
    (G : GenAt M Q.n₂ n₃ k Q.ng Q.nb' (Nc.c / 2) ρ L₀)
    (W : X.S.Summer N) (hQD : Q.D = M.𝔤.D) (hQs : P.s ≤ Q.s) (hna : X.na = Q.na)
    (hT : 3 * Q.nz ≤ X.T) (ht : ∀ i : X.I, (Q.n₂ + 2) * κ + P.loss ≤ t i)
    (ht' : ∀ i : X.I, 2 * Qc ≤ t i)
    (hn : P.nw ≤ N) (hn₃ : 2 * n₃ ≤ N) (hD : M.𝔤.D + M.𝔤.D ≤ N) (hκ : ∀ i, W.κ i = κ)
    {C : Finset X.I} {A : Finset (gen Ω)} {n : ℕ} (hC : Thin C) (hf : ∀ i ∈ C, (cp i).i = f)
    (hw : 0 < wt C) (hL : 2 * L₀ ≤ wt C) (hL' : Nc.C < Nc.s * V.α / 4 * wt C)
    (hU : wt (univ : Finset X.I) ≤ R * wt C) (hA : ∀ a ∈ A, a⁻¹ ∈ A)
    (hK : Nc.C * (1 + (Q.nb + k + 1) * (R * wt C)) ≤ n)
    (hm : exp (-(Nc.s * V.α / 4 * wt C)) ≤ Expansion.pr (gens Ω) n (· ∈ A)) :
    ∃ C' ⊆ C, ρ / 2 * wt C ≤ wt C' ∧
      Fl (A : Set (gen Ω)) (Q.len W.len P.s P.mx (dec M.𝔤).J X.T) C' (dp Q.nz) X.S.m := by
  have hα := V.α_pos
  have hμ : 0 < Nc.s * V.α := mul_pos Nc.s_pos hα
  have hcard : (Fintype.card X.I : ℝ) ≤ Nc.s * V.α / 4 * wt C := by
    have h1 := (card_le_wt ht' univ).trans hU
    rw [card_univ] at h1
    have hQ0 : (0 : ℝ) < Qc := by
      by_contra h
      have : (Qc : ℝ) ≤ 0 := not_lt.1 h
      have := mul_nonpos_of_nonpos_of_nonneg this (show 0 ≤ Nc.s * V.α / 4 by positivity)
      linarith
    refine le_of_mul_le_mul_left (h1.trans ?_) hQ0
    have := mul_le_mul_of_nonneg_right hQc hw.le
    linarith
  obtain ⟨n1, n2, -⟩ := lnum_at V Nc.s_pos Nc.hc hw le_rfl hL' hcard
  have hC0 : 0 ≤ Nc.C := zero_le_one.trans Nc.hC
  have hRw : 0 ≤ R * wt C := by positivity
  have hnk : ∀ j : ℕ, j ≤ Q.nb + k + 1 → ∀ w : ℝ, 0 ≤ w → w ≤ R * wt C →
      Nc.C * (1 + j * w) ≤ n := fun j hj w h0 h1 => le_trans (by
    have : (j : ℝ) ≤ Q.nb + k + 1 := by exact_mod_cast hj
    gcongr) hK
  have pA : Picks (X := X) (A : Set (gen Ω)) 1 (V.α * wt C) :=
    StrongApprox.Gl.picks_of Nc le_rfl (hnk 1 (by omega) _ (wt_nonneg _) hU) hm n1
  have hlog : log X.l ≤ X.T * (2 * (R * wt C)) := by
    have := mul_le_mul_of_nonneg_left hU (show (0 : ℝ) ≤ 2 * X.T by positivity)
    linarith [log_le_wt (X := X) f]
  have pB : Picks (X := X) (ball (A : Set (gen Ω)) 2 ∩ M.ker (X.mod X.na)) Q.nb (V.α * wt C) :=
    StrongApprox.Gl.picks_of Nc hnb ((hnk Q.nb (by omega) _ (wt_nonneg _) hU).trans
      (Nat.cast_le.2 (Nat.le_add_right n n))) (StrongApprox.Gl.mass_sq hA hm hlog)
      (by rw [hna, ← hQD]; exact n2)
  obtain ⟨h, C₁, hh, hC₁, hw₁, hx⟩ := exists_contract P pA C hf
  obtain ⟨Dd, hb, hg, hC₂, hw₂, hve⟩ := exists_dirs pB Set.inter_subset_right pA C₁
  have hhalf : wt C / 2 ≤ wt Dd.C := by
    have h1 : (P.s : ℝ) ≤ Q.s := Nat.cast_le.2 hQs
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ V.α * wt C by positivity)
    have h3 := congrArg (· * wt C) V.hα
    rw [← hQD] at hw₂
    linarith
  have hthin := hC.mono (hC₂.trans hC₁)
  have hf' : ∀ i ∈ Dd.C, (cp i).i = f := fun i hi => hf i (hC₁ (hC₂ hi))
  obtain ⟨j, hj⟩ := choose_if (Q := (· ∈ Dd.C)) fun i hi => exists_nrm P h (hx i (hC₂ hi))
  obtain ⟨-, -, n3⟩ := lnum_at V Nc.s_pos Nc.hc hw hhalf hL' hcard
  have hmany := many_of P h Nc hthin hj hk
    (hnk k (by omega) _ (wt_nonneg _) ((wt_mono (subset_univ _)).trans hU)) hm n3
  obtain ⟨C', hC', hw', ⟨Gp⟩⟩ := G Dd.C A (nsc P h j) hthin (by linarith)
    (fun i hi g _ => ⟨(loc_xi P h (hf' i hi) g).sc _, (hj i hi).2.2.1 g⟩) hmany
  refine ⟨C', hC'.trans (hC₂.trans hC₁), ?_, fill_of_prog P W h Q hQD hQs hna hT ht hn hn₃ hD hκ
    hh Dd hb.1 hg hC' (hthin.mono hC') (fun i hi => hf' i (hC' hi)) (fun i hi => hve i (hC' hi))
    (fun i hi => hj i (hC' hi)) Gp⟩
  have := mul_le_mul_of_nonneg_left hhalf hρ.le
  linarith

theorem le_sum' {r : ℕ} (g : Fin r → ℕ) (f : Fin r) : g f ≤ ∑ f, g f :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ f)

/-- The local construction for a fixed number of units. -/
theorem locAt (P : ∀ f : Fin M.𝔤.r, CPoly f) {Q : LP} (Nc : NC M) {θ R : ℝ}
    {k n₃ : ℕ} (V : LNum Q Nc.s Nc.c R k) (hR : 0 < R) (hθ : R * θ = 1) (hnb : 0 < Q.nb)
    (hk : 1 ≤ k) {ρ L₀ : ℝ} (hρ : 0 < ρ)
    (G : GenAt M Q.n₂ n₃ k Q.ng Q.nb' (Nc.c / 2) ρ L₀)
    (hQD : Q.D = M.𝔤.D) (hQs : ∀ f, (P f).s ≤ Q.s) {T : ℕ} (hT : 3 * Q.nz ≤ T) (c₀ : ℕ) :
    Nonempty (StrongApprox.Gl.LocAt M Q.na Q.nz c₀ (ρ / 2) T θ) := by
  have hα := V.α_pos
  have hμ : 0 < Nc.s * V.α / 4 := by have := Nc.s_pos; positivity
  have hC0 : 0 < Nc.C := zero_lt_one.trans_le Nc.hC
  obtain ⟨Qc, -, hQc⟩ := Shared.exists_nat_ge_div R hμ
  obtain ⟨sw⟩ := Calculus.nonempty_sumWord ((∑ f, (P f).nw) + 2 * n₃ + (M.𝔤.D + M.𝔤.D)) (2 * T)
  obtain ⟨κ, hκ⟩ := unif_dvdPow sw.D_pos
  let t₀ := (Q.n₂ + 2) * κ + (∑ f, (P f).loss) + 2 * Qc + sw.a₀
  refine ⟨⟨∑ f, Q.len sw.W.length (P f).s (P f).mx (dec M.𝔤).J T, t₀,
    max 1 (max (2 * L₀) ((Nc.C + 1) / (Nc.s * V.α / 4))), Nc.s * V.α / 4,
    Nc.C * (1 + (Q.nb + k + 1) * R), hμ, by positivity,
    fun {X} f C A n hna hXT _ ht hC hf hL hθw hA hK hm => ?_⟩⟩
  subst hXT
  have ht0 : ∀ i : X.I, t₀ ≤ t i := fun i => ht _ i.1.2
  have hw1 : 1 ≤ wt C := (le_max_left _ _).trans hL
  have hw : 0 < wt C := one_pos.trans_le hw1
  have hL1 : 2 * L₀ ≤ wt C := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL2 : Nc.C < Nc.s * V.α / 4 * wt C := by
    have := (div_le_iff₀ hμ).1 (((le_max_right _ _).trans (le_max_right _ _)).trans hL)
    linarith
  have hU : wt (univ : Finset X.I) ≤ R * wt C := by
    have := mul_le_mul_of_nonneg_left hθw hR.le
    rwa [← mul_assoc, hθ, one_mul] at this
  let W := summer' (X := X) sw (κ := κ) (fun i => Int.ofNat_le.2 (le_trans (by
      have : (Q.n₂ + 2) * κ + (∑ f, (P f).loss) + 2 * Qc + sw.a₀ ≤ t i := ht0 i
      omega) (Nat.le_mul_of_pos_left (t i) X.hna)))
    (fun i => (mf_le_dp le_rfl i).trans (by
      rw [← dp_mul]; exact dp_mono (Nat.le_mul_of_pos_right _ X.hna) i))
    fun i => hκ κ le_rfl _
  have hloss := le_sum' (fun f => (P f).loss) f
  have hnw := le_sum' (fun f => (P f).nw) f
  have hlen := le_sum' (fun f => Q.len sw.W.length (P f).s (P f).mx (dec M.𝔤).J X.T) f
  rw [neg_mul] at hm
  obtain ⟨C', hC', hw', hF⟩ := core (P f) Nc V hR hnb hk hQc hρ G W hQD (hQs f) hna hT
    (fun i => le_trans (by
      change _ ≤ (Q.n₂ + 2) * κ + (∑ f, (P f).loss) + 2 * Qc + sw.a₀
      omega) (ht0 i))
    (fun i => le_trans (by
      change _ ≤ (Q.n₂ + 2) * κ + (∑ f, (P f).loss) + 2 * Qc + sw.a₀
      omega) (ht0 i))
    (by omega) (by omega) (by omega) (fun _ => rfl) hC hf hw hL1 hL2 hU hA
    (le_trans (by
      calc _ ≤ Nc.C * (1 + wt C + (Q.nb + k + 1) * (R * (1 + wt C))) := by gcongr <;> linarith
        _ = _ := by ring) hK) hm
  refine ⟨C', hC', hw', hF.mono hlen subset_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    fun i _ => dp_le_mf (by omega) i⟩

/-- The local construction in one model. -/
theorem locGen (Hc : Shared.CentralC) (H : SumProduct.SumProdCardC) (Nc : NC M) {θ : ℝ}
    (hθ : 0 < θ) : Nonempty (StrongApprox.Gl.LocGen' M θ) := by
  let P : ∀ f : Fin M.𝔤.r, CPoly f := fun f => (nonempty_cpoly Hc f).some
  obtain ⟨s', hs'⟩ : ∃ s', s' = ∑ f, (P f).s := ⟨_, rfl⟩
  have hR : 0 < 1 / θ := by positivity
  obtain ⟨α, nb, sl, hα, hα', hnb0, hnb, hsl⟩ :=
    exists_lnum M.𝔤.D s' Nc.s_pos Nc.hc hR
  obtain ⟨n₂, n₃, k, nb', ρ, L₀, hρ, -, hk, hk', G⟩ := exists_gen H M (half_pos Nc.hc)
    (fun n₂ => LP.ng ⟨M.𝔤.D, s', nb, n₂, 0⟩) sl
  let Q : LP := ⟨M.𝔤.D, s', nb, n₂, nb'⟩
  let V : LNum Q Nc.s Nc.c (1 / θ) k := ⟨α, hα, hα', hnb, hsl k hk'⟩
  exact ⟨⟨Q.na, Q.nz, ρ / 2, 0, 3 * Q.nz, by unfold LP.na; omega, half_pos hρ, fun T hT _ =>
    locAt P Nc V hR (one_div_mul_cancel hθ.ne') hnb0 hk hρ G rfl
      (fun f => (le_sum' (fun f => (P f).s) f).trans hs'.ge) hT 0⟩⟩

end

end StrongApprox.Lc
