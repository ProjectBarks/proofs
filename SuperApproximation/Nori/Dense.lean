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

public import SuperApproximation.Nori.Nori

/-!
# Dense groups of rational automorphisms

A group of rational automorphisms with connected closure whose differences span the
enveloping algebra has test vectors spanning `𝔤`, and its reductions modulo large primes
satisfy the hypotheses of Nori's theorem.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix Filter
open SuperApproximation (Qbar red InGL evalAt)
open Shared (QMat QVec LieModel killing redM redV ConnPerfect Model glMat)
open Calculus.Ad (vec_eq_sum mat_eq_sum mat_ext)
open ProductTheory (MGrp MIrr)
open Expansion (zred sint sintMod SMat smod sqm sqm_inj adG)

noncomputable section

/-! ### Rational test vectors -/

variable (𝔤 : LieModel) in
/-- The test vector of a rational automorphism. -/
def wvQ (g : QMat 𝔤.D) : QVec 𝔤.D :=
  (killing 𝔤.ad)⁻¹ *ᵥ fun i => (𝔤.ad (Pi.single i 1) * (g ^ jN 𝔤.D - 1)).trace

section Char0
variable {𝔤 : LieModel} {K : Type} [Field K] [CharZero K] {D : ℕ}

theorem wv_rm (g : QMat 𝔤.D) : wv (rm K g) = rv K (wvQ 𝔤 g) := by
  rw [wv, wvQ, ← rm_mulVec, pr_apply, ← map_pow, ← map_one (rm K), ← map_sub]
  congr 2
  funext i
  rw [ktr_apply, ad_single, ← map_mul, rm_trace]; rfl

theorem aut_rm (g : GL (Fin 𝔤.D) ℚ) (hg : 𝔤.IsAut (g : QMat 𝔤.D)) : Aut (rm K (g : QMat 𝔤.D)) :=
  ⟨isHom_of_single (g.isUnit.map (rm K)) fun i => by
    rw [← rv_single, ad_rv, rm_mulVec, ad_rv, ← map_mul, ← map_mul, hg.2], rm_mem_spanK hg.1⟩

/-- Descent of membership in a span. -/
theorem mem_span_of_rv {S : Set (QVec D)} {x : QVec D}
    (h : rv K x ∈ Submodule.span K (rv K '' S)) : x ∈ Submodule.span ℚ S := by
  let T : Submodule K (Vec D K) :=
    { carrier := {y | ∀ φ : K →ₗ[ℚ] ℚ, (fun i => φ (y i)) ∈ Submodule.span ℚ S}
      add_mem' := fun ha hb φ => by
        simpa [Pi.add_def] using add_mem (ha φ) (hb φ)
      zero_mem' := fun φ => by
        simpa [Pi.zero_def] using zero_mem (Submodule.span ℚ S)
      smul_mem' := fun c y hy φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c) }
  have hT : Submodule.span K (rv K '' S) ≤ T := Submodule.span_le.2 (by
    rintro _ ⟨y, hy, rfl⟩ φ
    have : (fun i => φ (rv K y i)) = φ 1 • y := funext fun i => by
      rw [rv_apply, ← mul_one (y i : K), ← Rat.smul_def, map_smul]; exact mul_comm _ _
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hy))
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  have h1 : φ 1 = 1 := by simpa using LinearMap.congr_fun hφ 1
  have := hT h φ
  have e : (fun i => φ (rv K x i)) = x := funext fun i => by
    rw [rv_apply, ← mul_one (x i : K), ← Rat.smul_def, map_smul, h1, smul_eq_mul, mul_one]
  rwa [e] at this

theorem mem_span_rv {S : Set (QVec D)} {x : QVec D} (h : x ∈ Submodule.span ℚ S) :
    rv K x ∈ Submodule.span K (rv K '' S) := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [rv_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [rv_add]; exact add_mem hx hy
  | smul r x _ hx => rw [rv_smul]; exact Submodule.smul_mem _ _ hx

theorem crit_of_span {e : Mat 𝔤.D K} {H : Set (Mat 𝔤.D K)}
    (h : ∀ x, x ∈ Submodule.span K (wv '' H)) : Crit e H := fun f hf _ h0 =>
  hf.eq_zero fun x => (Submodule.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact h0 g hg) :
    _ ≤ LinearMap.ker f.mulVecLin) (h x)

/-- The representation read over `K`. -/
def repK (K : Type) [Field K] [CharZero K] {Γ : Type*} [Group Γ] (ρ : Γ →* GL (Fin D) ℚ) :
    Γ →* Mat D K := (rm K).toMonoidHom.comp ((Units.coeHom _).comp ρ)

end Char0

/-! ### Dense representations -/

/-- The hypotheses on a dense group of rational automorphisms. -/
structure DenseRep (q₀ : ℕ) (𝔤 : LieModel) {Γ : Type*} [Group Γ] (ρ : Γ →* GL (Fin 𝔤.D) ℚ) :
    Prop where
  int : ∀ g, InGL q₀ (ρ g)
  aut : ∀ g, 𝔤.IsAut (glMat (ρ g))
  conn : ConnPerfect ρ.range
  span : ∀ y ∈ 𝔤.E, y ∈ Submodule.span ℚ (Set.range fun g => glMat (ρ g) - 1)

theorem denseRep_of {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω) :
    DenseRep q₀ M.𝔤 M.ρ := ⟨M.int, M.aut, M.conn, M.span_sub⟩

theorem rm_qbar {D : ℕ} (g : GL (Fin D) ℚ) :
    rm Qbar (g : QMat D) = (Shared.toBar g : Mat D Qbar) :=
  Matrix.ext fun i j => (eq_ratCast (algebraMap ℚ Qbar) _).symm

theorem mirr_repK {D : ℕ} {Γ : Type*} [Group Γ] {ρ : Γ →* GL (Fin D) ℚ}
    (hc : ConnPerfect ρ.range) : MIrr (Set.range (repK Qbar ρ)) := by
  obtain ⟨G, H, -, hH, -, -, hI, -⟩ := Shared.zariski D ρ.range
  rw [hH, hc.1, Shared.zariskiGroup_eq, Shared.coe_zclG,
    Shared.zirr_zcl_iff] at hI
  have key : ∀ (P : MvPolynomial (Fin D × Fin D) Qbar) (g : Γ),
      evalAt (Shared.toBar (ρ g)) P = MvPolynomial.eval (fl (repK Qbar ρ g)) P := fun P g => by
    change _ = MvPolynomial.eval (fl (rm Qbar (ρ g : QMat D))) P
    rw [rm_qbar]; rfl
  refine ⟨⟨fl 1, 1, map_one _⟩, fun P Q h => ?_⟩
  have := hI.2 P Q (by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    rw [Shared.evalAt_mul, key, key]; exact h _ ⟨g, rfl⟩)
  refine this.imp (fun h => ?_) fun h => ?_ <;>
  · rintro s ⟨g, hg⟩
    have : s = fl (repK Qbar ρ g) := congrArg fl hg.symm
    rw [this, ← key]; exact h _ ⟨_, ⟨g, rfl⟩, rfl⟩

namespace DenseRep
variable {q₀ : ℕ} {𝔤 : LieModel} {Γ : Type*} [Group Γ] {ρ : Γ →* GL (Fin 𝔤.D) ℚ}
  (hρ : DenseRep q₀ 𝔤 ρ)
include hρ

theorem ad_mem_diff {K : Type} [Field K] [CharZero K] (x : Vec 𝔤.D K) :
    ad 𝔤 K x ∈ Submodule.span K ((· - 1) '' Set.range (repK K ρ)) := by
  refine mem_of_rv (S := Submodule.comap (ad 𝔤 K)
    (Submodule.span K ((· - 1) '' Set.range (repK K ρ)))) (fun x => ?_) x
  rw [Submodule.mem_comap, ad_rv]
  refine spanK_le ?_ (rm_mem_spanK' (hρ.span _ (Calculus.Ad.ad_mem_E x)))
  rintro _ ⟨g, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨g, rfl⟩, (map_sub (rm K) _ _).trans (by rw [map_one]; rfl) |>.symm⟩

theorem ad_mem_span {K : Type} [Field K] [CharZero K] (x : Vec 𝔤.D K) :
    ad 𝔤 K x ∈ Submodule.span K (Set.range (repK K ρ)) := by
  refine (Submodule.span_le.2 ?_) (hρ.ad_mem_diff x)
  rintro _ ⟨g, hg, rfl⟩
  exact sub_mem (Submodule.subset_span hg) (Submodule.subset_span ⟨1, map_one _⟩)

/-- The test vectors of a dense group span the Lie algebra. -/
theorem span_wvQ (x : QVec 𝔤.D) :
    x ∈ Submodule.span ℚ (Set.range fun g => wvQ 𝔤 (ρ g : QMat 𝔤.D)) := by
  let G := Set.range (repK Qbar ρ)
  have hA : ∀ g ∈ G, Aut g := by rintro _ ⟨g, rfl⟩; exact aut_rm _ (hρ.aut g)
  have hC : Crit 1 G := crit_of_irr (mgrp_range _) hA (mirr_repK hρ.conn) hρ.ad_mem_diff
  have hsp : Spans 1 G := fun x => by simpa using hρ.ad_mem_span x
  obtain ⟨f, hf, -, H⟩ := hsp.idem Idem.one (S := wv '' G) (fun x _ => one_mulVec x) (by
    rintro _ ⟨g, rfl⟩ _ ⟨_, ⟨h, rfl⟩, rfl⟩
    refine ⟨_, ⟨g * h * g⁻¹, rfl⟩, ?_⟩
    rw [map_mul, map_mul]
    exact wv_conj (hA _ ⟨g, rfl⟩).toIsHom (by rw [← map_mul, mul_inv_cancel, map_one]) _)
  have h0 : 1 - f = 0 := hC _ hf.compl (one_mul _) fun g hg => by
    rw [← (H _).1 (Submodule.subset_span ⟨g, hg, rfl⟩), mulVec_mulVec, hf.compl_mul, zero_mulVec]
  rw [sub_eq_zero] at h0
  subst h0
  refine mem_span_of_rv (K := Qbar) (Submodule.span_mono ?_ ((H _).2 (one_mulVec _)))
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨_, ⟨g, rfl⟩, (wv_rm _).symm⟩

theorem crit {K : Type} [Field K] [CharZero K] {H : Set (Mat 𝔤.D K)}
    (hH : Set.range (repK K ρ) ⊆ H) (e : Mat 𝔤.D K) : Crit e H :=
  crit_of_span (mem_of_rv fun x => Submodule.span_mono (by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨_, hH ⟨g, rfl⟩, wv_rm _⟩) (mem_span_rv (hρ.span_wvQ x)))

end DenseRep

/-! ### Reductions -/

open Classical in
/-- Reduction modulo `q`, trivial when `q` is not prime to `q₀`. -/
def rdHom {q₀ D : ℕ} {Γ : Type*} [Group Γ] (ρ : Γ →* GL (Fin D) ℚ) (hρ : ∀ g, InGL q₀ (ρ g))
    (q : ℕ) : Γ →* Mat D (ZMod q) :=
  if hq : q.Coprime q₀ then
    { toFun := fun g => red q (ρ g)
      map_one' := by rw [map_one, Expansion.red_one]
      map_mul' := fun g h => by rw [map_mul, Expansion.red_mul hq (hρ g) (hρ h)] }
  else 1

theorem rdHom_apply {q₀ D q : ℕ} {Γ : Type*} [Group Γ] {ρ : Γ →* GL (Fin D) ℚ}
    (hρ : ∀ g, InGL q₀ (ρ g)) (hq : q.Coprime q₀) (g : Γ) : rdHom ρ hρ q g = red q (ρ g) := by
  rw [rdHom, dif_pos hq]; rfl

theorem UP.m_rd {W : UP} {q₀ D : ℕ} (hq₀ : q₀ ≠ 0) {Γ : Type*} [Group Γ]
    {ρ : Γ →* GL (Fin D) ℚ} (hρ : ∀ g, InGL q₀ (ρ g)) (g : Γ) :
    W.m D (fun n => rdHom ρ hρ (W.p n) g) = repK W.K ρ g := by
  refine (UP.m_eq.2 ((W.ev_gt q₀).mono fun n hn => rdHom_apply hρ ?_ g)).trans (UP.m_rm _)
  exact (W.prime n).out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hq₀) hn)

theorem idemM_one (𝔤 : LieModel) (p : ℕ) : IdemM 𝔤 (1 : Mat 𝔤.D (ZMod p)) :=
  ⟨one_mem _, one_mul _⟩

theorem mem_autEM_one {𝔤 : LieModel} {p : ℕ} {g : Mat 𝔤.D (ZMod p)} (h : g ∈ autM 𝔤 p) :
    g ∈ autEM 𝔤 1 := ⟨h, by simp⟩

theorem isUnit_map {Γ A : Type*} [Group Γ] [Monoid A] (φ : Γ →* A) (g : Γ) : IsUnit (φ g) :=
  (Group.isUnit g).map φ

theorem adG_eq (𝔤 : LieModel) {p : ℕ} (x : Vec 𝔤.D (ZMod p)) : adG 𝔤 x = 𝔤.adMod p x := by
  rw [Expansion.adG_apply, LieModel.adMod]
  exact sum_congr rfl fun i _ => by rw [← Expansion.zq_adZ, Expansion.redM_zq]

/-- Rational automorphisms reduce to automorphisms. -/
theorem red_mem_autM {q₀ q : ℕ} {𝔤 : LieModel} (hq : q.Coprime q₀) (g : GL (Fin 𝔤.D) ℚ)
    (hi : InGL q₀ g) (hg : 𝔤.IsAut (g : QMat 𝔤.D)) : red q g ∈ autM 𝔤 q := by
  let A : SMat q₀ 𝔤.D := Expansion.liftMat (g : QMat 𝔤.D) fun i j => (hi i j).1
  have hA : red q g = smod hq A := rfl
  have h1 : red q g * red q g⁻¹ = 1 := by
    rw [← Expansion.red_mul hq hi ((Expansion.glS q₀ _).inv_mem hi), mul_inv_cancel, Expansion.red_one]
  refine ⟨⟨fun i a => ?_, fun x => ?_⟩, ⟨⟨_, _, h1, mul_eq_one_comm.1 h1⟩, rfl⟩⟩
  · obtain ⟨z, hz⟩ := Expansion.exists_zq (𝔤.sc_int i a)
    rw [← hz, Expansion.redM_zq, ← Expansion.smod_zs hq, hA, ← map_mul, ← map_mul]
    congr 1
    apply sqm_inj
    rw [map_mul, map_mul, Expansion.sqm_zs, hz]
    exact hg.1 i a
  · obtain ⟨z, rfl⟩ := Expansion.exists_cv x
    have : A * adG 𝔤 (Expansion.cv z) = adG 𝔤 (A *ᵥ Expansion.cv z) * A := by
      apply sqm_inj
      rw [map_mul, map_mul, Expansion.sqm_adG, Expansion.sqm_adG, Expansion.sqv_mulVec]
      exact hg.2 _
    have := congrArg (smod hq) this
    rw [map_mul, map_mul, Expansion.map_adG, Expansion.map_adG, ← Expansion.rv_eq hq (Expansion.cv z),
      ← Expansion.rv_eq hq (A *ᵥ Expansion.cv z),
      Expansion.rv_mulVec hq, Expansion.rv_cv, adG_eq, adG_eq] at this
    exact this

/-- The consequences of density modulo `p`. -/
structure DenseAt (𝔤 : LieModel) {Γ : Type*} [Group Γ] {p : ℕ} [Fact p.Prime]
    (φ : Γ →* Mat 𝔤.D (ZMod p)) : Prop where
  nori : NoriAt 𝔤 p
  aut : ∀ g, φ g ∈ autM 𝔤 p
  spans : SpansM 𝔤 1 (Set.range φ)
  crit : CritM 𝔤 1 (Set.range φ)

theorem DenseRep.large {q₀ : ℕ} {𝔤 : LieModel} {Γ : Type*} [Group Γ]
    {ρ : Γ →* GL (Fin 𝔤.D) ℚ} (hρ : DenseRep q₀ 𝔤 ρ) (hq₀ : q₀ ≠ 0) :
    Large fun p => ∀ [Fact p.Prime], DenseAt 𝔤 (rdHom ρ hρ.int p) :=
  large_of_up fun W => by
  open UP in
  have hsub : Set.range (repK W.K ρ) ⊆ W.SM fun n => Set.range (rdHom ρ hρ.int (W.p n)) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, Eventually.of_forall fun n => ⟨g, rfl⟩, m_rd hq₀ hρ.int g⟩
  have h2 : W.Ev fun n => SpansM 𝔤 1 (Set.range (rdHom ρ hρ.int (W.p n))) :=
    UP.spans_iff.1 fun x => by
      simpa using Submodule.span_mono hsub (hρ.ad_mem_span x)
  have h3 : W.Ev fun n => CritM 𝔤 1 (Set.range (rdHom ρ hρ.int (W.p n))) :=
    UP.crit_iff.1 (hρ.crit hsub _)
  filter_upwards [UP.ev_large (W := W) (large_nori 𝔤), W.ev_gt q₀, h2, h3] with n h0 hn h2 h3
  refine fun {_} => ⟨h0, fun g => ?_, h2, h3⟩
  rw [rdHom_apply _ ((W.prime n).out.coprime_iff_not_dvd.2
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hq₀) hn))]
  exact red_mem_autM ((W.prime n).out.coprime_iff_not_dvd.2
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hq₀) hn)) _ (hρ.int g) (hρ.aut g)

end

end StrongApprox
