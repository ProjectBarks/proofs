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
public import DegreeSixKernel.LayerExclusion.AB.Win
public import DegreeSixKernel.LayerExclusion.AB.Layer
public import DegreeSixKernel.LayerExclusion.AB.Exist
public import DegreeSixKernel.LayerExclusion.L.Unif
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Generic steps of Proposition 21 and Lemma 22. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.AB

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open LayerExclusion.L Module

/-! ## The layer cut out by an orbit -/

section Lay
variable {X : Ext} {l : ℕ} [Fact l.Prime]

/-- The common kernel of the translates of `y`. -/
def oLay (y : W X l) : Subgroup X.E where
  carrier := {x | ∃ hx : x ∈ X.C, ∀ g, (repA X l g y).1 ⟨x, hx⟩ = 0}
  one_mem' := ⟨X.C.one_mem, fun g => W.map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨X.C.mul_mem ha hb, fun g => (W.map_mul _ ⟨_, ha⟩ ⟨_, hb⟩).trans (by simp [ha', hb'])⟩
  inv_mem' := by
    rintro _ ⟨ha, ha'⟩
    exact ⟨X.C.inv_mem ha, fun g => (W.map_inv _ ⟨_, ha⟩).trans (by simp [ha'])⟩

theorem mem_oLay {y : W X l} {c : X.C} : (c : X.E) ∈ oLay y ↔ ∀ g, (repA X l g y).1 c = 0 :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨c.2, h⟩⟩

theorem apply_cj (e : X.E) (y : W X l) (c : X.C) :
    y.1 (X.cj e c) = (repA X l (X.θ e)⁻¹ y).1 c := by
  rw [← map_inv, repA_θ, repE_apply, inv_inv]

instance (y : W X l) : (oLay y).Normal := ⟨by
  rintro x ⟨hx, h⟩ e
  refine (mem_oLay (c := X.cj e ⟨x, hx⟩)).2 fun g => ?_
  rw [apply_cj, ← rep_mul]; exact h _⟩

theorem oLay_le (y : W X l) : oLay y ≤ X.C := fun _ h => h.1

theorem isClosed_oLay (y : W X l) : IsClosed (oLay y : Set X.E) := by
  have : (oLay y : Set X.E) = X.C.subtype '' ⋂ g, (W.ker (repA X l g y) : Set X.C) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩; exact ⟨⟨x, hx⟩, Set.mem_iInter.mpr h, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact mem_oLay.mpr (Set.mem_iInter.mp hc)
  rw [this]
  exact (show IsClosedMap X.C.subtype from X.compact_C.isClosed.isClosedMap_subtype_val) _
    (isClosed_iInter fun g => Subgroup.isClosed_of_isOpen _ (W.isOpen_ker _))

theorem cm_mem_oLay {y : W X l} {e : X.E} (he : X.θ e ∈ orbitKer (repA X l) y) :
    ∀ c ∈ X.C, cm e c ∈ oLay y := fun c hc => by
  change ((X.cj e ⟨c, hc⟩ * (⟨c, hc⟩ : X.C)⁻¹ : X.C) : X.E) ∈ _
  refine mem_oLay.2 fun g => ?_
  have h : X.θ e⁻¹ ∈ orbitKer (repA X l) y := by rw [map_inv]; exact inv_mem he
  rw [W.map_mul, W.map_inv, apply_cj, ← map_inv]
  rw [h g, add_neg_cancel]

theorem mem_orbitKer_of_le {F V A : Type*} [Field F] [AddCommGroup V] [Module F V] [Group A]
    {ρ : Representation F A V} {y : V} {D : Subgroup A} [D.Normal] (h : D ≤ stab ρ y)
    {d : A} (hd : d ∈ D) : d ∈ orbitKer ρ y := fun g => by
  have h1 : ρ (g⁻¹ * d * g⁻¹⁻¹) y = y := h (Subgroup.Normal.conj_mem _ hd g⁻¹)
  rw [inv_inv] at h1
  rw [rep_swap ρ (g' := g) (h' := g⁻¹ * d * g) (by group), h1]

theorem exists_lift_oLay {y : W X l} {a : X.A} (h : a ∈ orbitKer (repA X l) y) :
    ∃ e : X.E, X.θ e = a ∧ ∀ c ∈ X.C, cm e c ∈ oLay y :=
  ⟨lift a, θ_lift a, cm_mem_oLay (by rwa [θ_lift])⟩

instance : (layer X l).Normal := (isLayer (X := X) (l := l)).2.1

theorem exists_open_ext1 (y : W X l) : ∃ U : Subgroup X.A,
    (∃ O : Subgroup X.E, IsOpen (O : Set X.E) ∧ O.map X.θ = U) ∧ U ≤ stab (repA X l) y ∧
      ∀ B : Subgroup X.A, B ≤ U → y ∈ extSub l B := by
  obtain ⟨U, h1, h2, h3⟩ := exists_open_ext fun _ : Unit => y
  exact ⟨U, h1, h2 (), fun B hB => h3 B hB ()⟩

/-- A quotient packaged for `Site.rawWin`. -/
theorem Spl.exists_quot [TopologicalSpace X.A] {p : ℕ} (S : Spl X p) {Δ : Subgroup X.E}
    (hΔ : Δ = S.D) (hp : p.Prime) (hpl : (p : ZMod l) ≠ 0) {Y : Submodule (ZMod l) (W X l)}
    [FiniteDimensional (ZMod l) Y] (hY : ∀ a ∈ S.K, ∀ y ∈ Y, repA X l a y ∈ Y)
    (hext : ∀ y ∈ Y, y ∈ extSub l S.Vout) (hfix : ∀ y ∈ Y, ∀ a ∈ S.V, repA X l a y = y) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : Δ →* Q) (B : Subgroup Q) (_ : B.Normal)
      (O : Subgroup X.E), IsOpen (O : Set X.E) ∧ (∀ e : Δ, (e : X.E) ∈ O → f e = 1) ∧
      (∀ e : Δ, X.θ e ∈ S.V → f e ∈ B) ∧ (∀ q ∈ B, ∃ e : Δ, X.θ e ∈ S.V ∧ f e = q) ∧
      Nat.card B ≤ l ^ finrank (ZMod l) Y ∧
      ∀ (x y c : Δ) (t : X.A) (k : ℕ), X.θ (cm x c : Δ) = t → c⁻¹ = c → Commute t (X.θ y) →
        k ≤ S.qRank Y t (X.θ y) (X.θ c) →
        (Nat.card (commSet (QuotientGroup.mk' B) (f c) (QuotientGroup.mk' B (f x))
          (QuotientGroup.mk' B (f y))) : ℝ) ≤ (1 / l : ℝ) ^ k * Nat.card B := by
  obtain ⟨R, O, hRP, hO, hker, hfin, hrank, hcat⟩ :=
    Spl.exists_cq' hΔ (S.exists_cq hp hpl hY hext hfix)
  have : R.P.FiniteIndex := ⟨by
    rw [hRP, hΔ]; exact T.relIndex_ne_zero_of_isOpen S.compact (S.isOpen_pre S.isOpen_V)⟩
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  refine ⟨R.Q, inferInstance, R.finite_Q, R.pr, R.B, inferInstance, O, hO, hker,
    fun e he => R.pr_mem_B (hRP.ge he), ?_,
    R.card_B_le.trans (Nat.pow_le_pow_right (Fact.out : l.Prime).pos hrank),
    fun x y c t k ht hc hcomm hk => ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    exact ⟨e, hRP.le he, rfl⟩
  · subst ht
    have h : (Nat.card (commSet (QuotientGroup.mk' R.B) (R.pr c) (QuotientGroup.mk' R.B (R.pr x))
        (QuotientGroup.mk' R.B (R.pr y))) : ℝ) * (l : ℝ) ^ k ≤ Nat.card R.B := by
      exact_mod_cast hcat x y c k hc hcomm hk
    rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h

end Lay

theorem closure_eq_top_of_equiv {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H] (e : G ≃* H)
    (he : Continuous e.symm) (h : (commutator H).topologicalClosure = ⊤) :
    (commutator G).topologicalClosure = ⊤ := by
  refine top_unique fun g _ => ?_
  have hle : commutator H ≤ (commutator G).topologicalClosure.comap e.symm.toMonoidHom := by
    rw [← Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.map_commutator]
    exact (Subgroup.commutator_mono le_top le_top).trans (Subgroup.le_topologicalClosure _)
  have hc : IsClosed (((commutator G).topologicalClosure.comap e.symm.toMonoidHom : Subgroup H) :
      Set H) := (Subgroup.isClosed_topologicalClosure _).preimage he
  have h2 : e g ∈ (commutator H).topologicalClosure := h ▸ Subgroup.mem_top _
  have h3 : e.symm (e g) ∈ (commutator G).topologicalClosure :=
    Subgroup.topologicalClosure_minimal _ hle hc h2
  rwa [e.symm_apply_apply] at h3

/-! ## Orbits -/

section Orb
variable {F V A : Type*} [Field F] [AddCommGroup V] [Module F V] [Group A]
  {ρ : Representation F A V} {y : V}

theorem rep_swap_fix {a b b' : A} (e : a * b = b * b') (h : b' ∈ stab ρ y) :
    ρ a (ρ b y) = ρ b y := by rw [rep_swap ρ e, mem_stab.1 h]

theorem rep_swap_fix_iff {a b b' : A} (e : a * b = b * b') :
    ρ a (ρ b y) = ρ b y ↔ b' ∈ stab ρ y :=
  ⟨fun h => rep_inj ρ b (by rw [← rep_swap ρ e, h]), rep_swap_fix e⟩

theorem fix_orbit {K : Subgroup A} {V' : Subgroup A} {b a : A}
    (hK : ∀ k ∈ K, k⁻¹ * a * k ∈ V') (hV : ∀ a ∈ V', b⁻¹ * a * b ∈ stab ρ y) {z : V}
    (hz : z ∈ orbitSpan ρ K (ρ b y)) : ρ a z = z :=
  fixed_of_mem_orbitSpan (fun k hk => by
    rw [rep_swap ρ (g' := k) (h' := k⁻¹ * a * k) (by group),
      rep_swap_fix (b' := b⁻¹ * (k⁻¹ * a * k) * b) (by group) (hV _ (hK k hk))]) hz

theorem conj_apply_eq {w b : A} (hw : w ∈ stab ρ y) :
    ρ (w * b * w⁻¹) y = ρ w (ρ b y) := by
  rw [rep_mul, rep_mul, mem_stab.1 (inv_mem hw)]

theorem conj_apply_mem {K : Subgroup A} {w b : A} (hwK : w ∈ K) (hw : w ∈ stab ρ y) :
    ρ (w * b * w⁻¹) y ∈ orbitSpan ρ K (ρ b y) := by
  rw [conj_apply_eq hw]; exact apply_mem_orbitSpan hwK

theorem finite_orbit {K V' : Subgroup A} {w : V} {ι : Type*} (T : Finset ι) (r : ι → A)
    (hfix : ∀ a ∈ V', ρ a w = w) (hcov : ∀ k ∈ K, ∃ t ∈ T, (r t)⁻¹ * k ∈ V') :
    FiniteDimensional F (orbitSpan ρ K w) ∧ finrank F (orbitSpan ρ K w) ≤ T.card := by
  classical
  obtain ⟨h1, h2⟩ := finrank_orbitSpan_le (ρ := ρ) (K := K) (w := w) (T.image fun t => ρ (r t) w)
    fun k hk => by
      obtain ⟨t, ht, h⟩ := hcov k hk
      refine Finset.mem_image.2 ⟨t, ht, ?_⟩
      conv_rhs => rw [← mul_inv_cancel_left (r t) k, rep_mul, hfix _ h]
  exact ⟨h1, h2.trans Finset.card_image_le⟩

end Orb

/-! ## Local data with a cocharacter -/

section Loc
variable {v : Place} {F V A : Type*} [Field F] [AddCommGroup V] [Module F V] [Group A]

theorem u_mul_b_aux {Λ : LocL v A} {b : A} {N : ℕ}
    (hb : ∀ x, b * Λ.u x = Λ.u (pp v N • x) * b) (x : Vc v) :
    Λ.u x * b = b * Λ.u ((pp v N)⁻¹ • x) := by
  rw [hb, smul_smul, mul_inv_cancel₀ (pp_ne _), one_smul]

theorem not_dp_deep {N : ℕ} (hN : 1 ≤ N) :
    Dp2 (N - 1) (pp v (N - 1) • (fun _ => 1 : Vc v)) ∧
      ¬ Dp2 0 ((pp v N)⁻¹ • (pp v (N - 1) • (fun _ => 1 : Vc v))) := by
  refine ⟨fun _ => by simpa using Dp.self (v := v) (N - 1), fun h => not_dp_one (v := v) ?_⟩
  have h1 : Dp2 (N + 0) (pp v (N - 1) • (fun _ => 1 : Vc v)) := dp2_inv_smul_iff.1 h
  rw [show N + 0 = N - 1 + 1 by omega] at h1
  exact dp2_smul_iff.1 h1 (true, true, true)

/-- The starting vector for `LocL.le_rank`. -/
theorem LocL.start {Λ : LocL v A} {ρ : Representation F A V} {Y : Submodule F V} {y : V}
    {b : A} {N : ℕ} (hN : 1 ≤ N) (hb : ∀ x, b * Λ.u x = Λ.u (pp v N • x) * b)
    (hL : ∀ g ∈ LeviG v, Commute (Λ.s g) b) (hfix : ∀ g ∈ Cg v 0, Λ.s g ∈ stab ρ y)
    (hmove : ∀ x, Λ.u x ∈ stab ρ y → Dp2 0 x) (hY : ρ b y ∈ Y) :
    ρ b y ∈ Λ.base ρ Y N ∧ ∃ x, Dp2 (N - 1) x ∧ ρ (Λ.u x) (ρ b y) ≠ ρ b y := by
  have hu : ∀ x, Dp2 0 x → Λ.u x ∈ stab ρ y := fun x hx => by
    rw [Λ.u_eq x hx]; exact hfix _ (un_mem_Cg.2 hx)
  refine ⟨LocL.mem_base.2 ⟨⟨hY, fun x hx => rep_swap_fix (u_mul_b_aux hb x)
    (hu _ ((dp2_inv_smul_iff (n := 0)).2 hx))⟩, fun g hg _ =>
      rep_swap_fix (hL g hg).eq (hfix g hg.1)⟩, _, (not_dp_deep hN).1, fun h =>
    (not_dp_deep hN).2 (hmove _ ((rep_swap_fix_iff (u_mul_b_aux hb _)).1 h))⟩

/-- `LocL.le_rank` for a translated seed, with `t`, `s` having parts outside `v`. -/
theorem LocL.rank_of {Λ : LocL v A} {ρ : Representation F A V} {K H : Subgroup A}
    {Y : Submodule F V} [FiniteDimensional F Y] {N : ℕ} (hp : (v.prime : F) ≠ 0)
    (hv : 5 ≤ v.prime) (hN : 2 ≤ N) (hK : ∀ k ∈ K, Pres ρ Y k)
    (hsK : ∀ g ∈ Cg v 0, Λ.s g ∈ K) (hHK : H ≤ K) (hHn : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H)
    (hH : ∀ g ∈ Cg v 1, Λ.s g ∈ H) {y : V} {b : A}
    (hb : ∀ x, b * Λ.u x = Λ.u (pp v N • x) * b)
    (hL : ∀ g ∈ LeviG v, Commute (Λ.s g) b) (hfix : ∀ g ∈ Cg v 0, Λ.s g ∈ stab ρ y)
    (hmove : ∀ x, Λ.u x ∈ stab ρ y → Dp2 0 x) (hY : ρ b y ∈ Y)
    {τ σ : Tor v} {κ : Ix → OU v} (hκ : ∀ p, xv (kapR N κ) p * xv (kapR N κ) (swP p) = 1)
    {o o' c : A} (ho : ∀ g ∈ Cg v 0, Commute (Λ.s g) o) (ho'K : o' ∈ K)
    (ho' : ∀ g ∈ Cg v 0, Commute (Λ.s g) o') (hofix : ∀ z ∈ Y, ρ o z = z)
    (hcK : c ∈ K) (hc' : Λ.Acts c (swH (kapR N κ)))
    (hcq : ∀ q ∈ Λ.qSet N, ∃ q' ∈ Λ.qSet N, q * c = c * q')
    (hord : Tor.emb v (τ ^ orderOf (Tor.rr N τ)) ∈ Cg v N)
    (hσ : ∀ x y, cyc (Tor.rr N τ) x = cyc (Tor.rr N τ) y →
      cyc (Tor.rr N τ) (swp (kapR N κ) x) = cyc (Tor.rr N τ) (swp (kapR N κ) y))
    {k : ℕ} (hfam : ∀ x : Xi v N, ∃ (d : Fin 3 → RU v N) (T : Finset (Xi v N)), k ≤ T.card ∧
      IsQuadFamily (Tor.rr N τ) (Tor.rr N σ) (swp (kapR N κ)) T ∧
      ∀ y ∈ T, ∃ z : RU v N, y = scl (z ^ 3) * (tor d * x)) :
    k ≤ finrank F ((aug ρ H Y ⊓ fixedBy (ρ (o * Λ.s (Tor.emb v τ)))).map
      ((ρ c - 1) * (ρ (o' * Λ.s (Tor.emb v σ)) - 1) : End F V)) := by
  obtain ⟨hw, x₀, hx₀, hmv⟩ := LocL.start (by omega) hb hL hfix hmove hY
  have hHY : ∀ h ∈ H, Pres ρ Y h := fun h hh => hK h (hHK hh)
  have hAY := aug_le_self (ρ := ρ) hHY
  have hA : ∀ g ∈ K, Pres ρ (aug ρ H Y) g := fun g hg z hz => aug_stable (hHn g hg) (hK g hg) hz
  have hAs : ∀ g ∈ LeviG v, Λ.Norm ρ (aug ρ H Y) N (Λ.s g) := fun g hg =>
    LocL.norm_s hg (hA _ (hsK g hg.1))
  have hq : ∀ o, (∀ g ∈ Cg v 0, Commute (Λ.s g) o) → ∀ q ∈ Λ.qSet N, Commute q o := by
    rintro o ho _ ⟨g, hg, rfl⟩; exact ho g hg.1.1
  have hu : ∀ o, (∀ g ∈ Cg v 0, Commute (Λ.s g) o) → ∀ x, Dp2 0 x → Commute (Λ.u x) o :=
    fun o ho x hx => by rw [Λ.u_eq x hx]; exact ho _ (un_mem_Cg.2 hx)
  refine LocL.le_rank hp hv hN (fun x hx => ?_) (fun g hg => hK _ (hsK g hg.1)) (fun x hx => ?_)
    hHY (fun g hg => hHn _ (hsK g hg)) hw hx₀ hmv hκ
    ((hAs _ (tor_mem_LeviG τ)).mul_left (fun z hz => by rwa [hofix z (hAY hz)]) (hq o ho))
    ((LocL.acts_tor τ).mul_left (hu o ho))
    ((hAs _ (tor_mem_LeviG σ)).mul_left (hA o' ho'K) (hq o' ho'))
    ((LocL.acts_tor σ).mul_left (hu o' ho')) ⟨hA c hcK, hcq⟩ hc' (fun z hz => ?_) hσ hfam
  · rw [Λ.u_eq x hx]; exact hK _ (hsK _ (un_mem_Cg.2 hx))
  · rw [Λ.u_eq x (dp2_zero_of hx)]; exact hH _ (un_mem_Cg.2 hx)
  · have hz' : z ∈ Y := hAY (LocL.base_le hz)
    have hsp : ∀ j, Λ.s (Tor.emb v (τ ^ j)) = Λ.s (Tor.emb v τ) ^ j := fun j => by
      induction j with
      | zero =>
        have := Λ.s_mul 1 (one_mem _) 1 (one_mem _)
        rw [pow_zero, pow_zero, map_one]; simpa using this
      | succ j ih => rw [pow_succ, pow_succ, map_mul, Λ.s_mul _ (τ ^ j).emb_mem _ τ.emb_mem, ih]
    have hof : ∀ j, ∀ z ∈ Y, ρ (o ^ j) z = z := fun j z hz => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, rep_mul, hofix z hz, ih]
    rw [(ho _ τ.emb_mem).symm.mul_pow, ← hsp, rep_mul, (LocL.mem_base.1 hz).2 _ (tor_mem_LeviG _) hord]
    exact hof _ z hz'

end Loc

end

end LayerExclusion.AB
end
