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

public import ThinPart.LieArith.CvItw

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Absorption with exponent one for certified fixed points -/

open LevelTheory.Loc (UP Large ev_all ev_ex Unip)
open LevelTheory.Loc.UP Filter
open WeightModel.HW (Vld nn bk tm dat bd IsM tm_bd)
open Shared.Tr (xg g0_ind)

section Crit
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D} {F : Type} [Field F]

theorem nz_iff {i : Fin S.r} {T : Mat (nn S) F} : Nz i T ↔ rows i T ≠ 0 := by
  refine ⟨fun ⟨p, q, e, h0⟩ H => h0 ?_, fun H => ?_⟩
  · have := congrFun (congrFun H p) q; rwa [rows_apply, if_pos e] at this
  · by_contra! H'
    refine H (Matrix.ext fun p q => ?_)
    rw [rows_apply]; split_ifs with e
    · by_contra h0; exact H' ⟨p, q, e, h0⟩
    · rfl

theorem Itw.rows {U : Mat D F} {T : Mat (nn S) F} (H : Itw h U T) (i : Fin S.r) :
    Itw h U (rows i T) := fun l => by rw [rows_mul', H, rows_mul (tm_bd h _)]

theorem Itw.smul {U : Mat D F} {T : Mat (nn S) F} (H : Itw h U T) (c : F) : Itw h U (c • T) :=
  fun l => by rw [smul_mul_assoc, mul_smul_comm, H]

theorem twU_map {F' : Type} [Field F'] (f : F →+* F') {σ : F →+* F} {τ : F' →+* F'}
    (e : ∀ a, τ (f a) = f (σ a)) (C : (Mat D F)ˣ) : (twU σ C).map f = twU τ ((C : Mat D F).map f) := by
  rw [twU_eq, ← coe_mu, ← coe_mu, twU_eq, map_mul, map_inv,
    show mu f (mu σ C) = mu τ (mu f C) from Units.ext (Matrix.ext fun _ _ => (e _).symm)]

/-- Certificates descend along field embeddings. -/
theorem Cert.of_map {F' : Type} [Field F'] (f : F →+* F') {U : Mat D F} {A A' : Mat (nn S) F}
    (H : Cert h (U.map f) (A.map f) (A'.map f)) : Cert h U A A' := fun i => by
  obtain ⟨T, h1, ⟨p, q, e, h0⟩, h2⟩ := H i
  obtain ⟨ρ, hρ0, hρ⟩ := exists_proj f h0
  refine ⟨T.map ρ, fun l => ?_, ⟨p, q, e, hρ0⟩, ?_⟩
  · have := congrArg (·.map ρ) (h1 l)
    simp only [← comp_single f, map_mv, ← tm_map, proj_mul_left hρ, proj_mul_right hρ] at this
    exact this
  · have := congrArg (·.map ρ) h2
    simpa only [proj_mul_left hρ, proj_mul_right hρ] using this

variable [CharZero F] [IsAlgClosed F] {P : Rep (dat S h) F} {Γ : Rep.Gal P.adj} {ψ : P.G0 →* P.G0}

/-- The matrix of an element of the cover. -/
abbrev mat (g : P.G0) : Mat (nn S) F := ((g : Pr (dat S h) F).1 : Mat (nn S) F)

/-- The automorphism underlying a semilinear action. -/
abbrev uOf (Γ : Rep.Gal P.adj) : (Mat D F)ˣ := Γ.u.2

theorem twU_mem {K : Type} [Field K] {σ : F →+* F} {f : K →+* F} (hf : ∀ a, σ (f a) = f a)
    {c : Bracket D K} {C : (Mat D F)ˣ} (hC : Iso (c.map f) (cf h F) C) :
    C * (mu σ C)⁻¹ ∈ autGroup (cf h F) := by
  have hb : (c.map f).map σ = c.map f := by funext i j l; exact hf _
  have h1 : Iso (c.map f) (cf h F) (mu σ C : (Mat D F)ˣ) := by
    have := hC.map σ; rwa [hb, cf_map] at this
  exact hC.mul h1.inv

/-- Intertwiners of the Lie algebra intertwine the lift. -/
theorem Itw.lft (hP : IsM P) (L : Rep.Lft Γ ψ) {T : Mat (nn S) F}
    (H : Itw h (uOf Γ : Mat D F) T) (g : P.G0) :
    T * (mat g).map Γ.σ.toRingHom = mat (ψ g) * T := by
  refine (g0_ind P (p := fun g => T * (mat g).map Γ.σ.toRingHom = mat (ψ g) * T) ?_
    (fun g g' a b => ?_) fun i t => ?_) g
  · rw [map_one]
    change T * (1 : Mat (nn S) F).map _ = 1 * T
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]
  · change T * (mat g * mat g').map _ = _
    rw [Matrix.map_mul, ← mul_assoc, a, mul_assoc, b, map_mul, ← mul_assoc]; rfl
  · have hn := (Rep.nil_e (P := P) i).smul t
    change T * (((P.E _).1 : Mat (nn S) F)).map _ =
      (((ψ ⟨P.E _, Rep.E_mem0 hn⟩ : Pr (dat S h) F)).1 : Mat (nn S) F) * T
    rw [L.exp _ hn, Rep.coe_E_fst hn, Rep.coe_E_fst (Rep.nil_of_ad (P := P) (Γ.nil_θ hn.ad)),
      ← nilExp_map, hP, tm_map]
    exact nilExp_intw (H.all _)

/-- **The criterion.** A certificate forces the lift to fix `g`. -/
theorem Cert.fix (hP : IsM P) (hv : Vld h) (L : Rep.Lft Γ ψ) {g : P.G0}
    (hg : (ψ g : Pr (dat S h) F).2 = (g : Pr (dat S h) F).2)
    (H : Cert h (uOf Γ : Mat D F) (mat g) ((mat g).map Γ.σ.toRingHom)) : ψ g = g := by
  have hz : ((((ψ g)⁻¹ * g : P.G0) : Pr (dat S h) F)).2 = 1 := by
    rw [Subgroup.coe_mul, Prod.snd_mul, Subgroup.coe_inv, Prod.snd_inv, hg, inv_mul_cancel]
  have r := rec_of_mem (hv := hv) hP ((ψ g)⁻¹ * g).2
  rw [hz] at r
  have := det_c0 hv _ r fun i => by
    obtain ⟨T, h1, h2, h3⟩ := H i
    refine ⟨_, h2, ?_⟩
    change mat ((ψ g)⁻¹) * mat g * T = T
    rw [mul_assoc, ← h3, h1.lft hP L, ← mul_assoc,
      show mat ((ψ g)⁻¹) * mat (ψ g) = 1 from Units.inv_mul (ψ g).1.1, one_mul]
  have e : (ψ g)⁻¹ * g = 1 := Subtype.ext (Prod.ext (Units.ext this) hz)
  exact inv_mul_eq_one.1 e

end Crit

/-! ### Transfer -/

section Tr
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D} {hv : Vld h}

/-- Entrywise Frobenius. -/
def fq (K : Type) [Field K] {E : Type} [Field E] {m : ℕ} (A : Mat m E) : Mat m E :=
  A.map (· ^ Nat.card K)

/-- The certificate for the Frobenius. -/
def FCert (h : S.r + S.m = D) (K : Type) [Field K] {E : Type} [Field E] (C : Mat D E)
    (A : Mat (nn S) E) : Prop := Cert h (C * (fq K C)⁻¹) A (fq K A)

section Up
variable {W : UP}

theorem nz_up {i : Fin S.r} {T : ∀ n, Mat (nn S) (W.F n)} (H : W.Ev fun n => Nz i (T n)) :
    Nz i (W.m _ T) := by
  have e : rows i (W.m _ T) = W.m _ fun n => rows i (T n) := Matrix.ext fun p q => by
    rw [rows_apply, m_apply]
    by_cases e : bk S p = i
    · simp only [rows_apply, e, if_true, m_apply]
    · rw [if_neg e]; exact (map_zero W.π).symm.trans (congrArg _ (funext fun n => by simp [rows_apply, e]))
  rw [nz_iff, e, Ne, m_zero]
  exact fun h0 => (H.and h0).exists.elim fun _ h => nz_iff.1 h.1 h.2

theorem cert_up {U : ∀ n, Mat D (W.F n)} {A A' : ∀ n, Mat (nn S) (W.F n)}
    (H : W.Ev fun n => Cert h (U n) (A n) (A' n)) : Cert h (W.m _ U) (W.m _ A) (W.m _ A') :=
  fun i => by
    obtain ⟨T, hT⟩ := ev_ex (H.mono fun _ H => H i)
    refine ⟨W.m _ T, fun l => ?_, nz_up (hT.mono fun _ H => H.2.1), ?_⟩
    · rw [← v_single, ← m_mulVec, ← m_tm, ← m_tm, ← m_mul, ← m_mul, m_eq]
      exact hT.mono fun _ H => H.1 l
    · rw [← m_mul, ← m_mul, m_eq]; exact hT.mono fun _ H => H.2.2

end Up

theorem σ_m (T : UP2) {m : ℕ} (A : ∀ n, Mat m (T.V.F n)) :
    (T.V.m m A).map T.σ.toRingHom = T.V.m m fun n => fq (T.W.F n) (A n) :=
  Matrix.ext fun _ _ => (UP2.σ_π _).trans (congrArg _ (funext fun n => by
    simp only [fq, map_apply, Nat.card_eq_fintype_card]; rfl))

variable (hv) in
/-- **Absorption.** A monoid containing, over every unipotent automorphism defined over `K`,
some recognized matrix contains all recognized matrices fixed by the lifted Frobenius. -/
def Abs1 (K : Type) [Field K] : Prop :=
  ∀ c : Bracket D K, IsSemisimple c → ∀ C : (Mat D (AlgebraicClosure K))ˣ,
    Iso (c.map (algebraMap K (AlgebraicClosure K))) (cf h _) C →
    ∀ H : Submonoid (Mat (nn S) (AlgebraicClosure K)),
    (∀ u, Unip c u → ∃ A ∈ H, Rec hv A (cju C (u.map (algebraMap K (AlgebraicClosure K))))) →
    ∀ A (a : Mat D K), Rec hv A (cju C (a.map (algebraMap K (AlgebraicClosure K)))) →
      FCert h K (C : Mat D _) A → A ∈ H

/-- The statement transferred in each component. -/
def Abs1' (hv : Vld h) (K : Type) [Field K] (E : Type) [Field E] [Algebra K E] (p : ℕ)
    (c : Bracket D K) (C : Mat D E) (A : Mat (nn S) E) (a : Mat D K) : Prop :=
  IsSemisimple c → IsUnit C → Iso (c.map (algebraMap K E)) (cf h E) C →
    Rec hv A (C * a.map (algebraMap K E) * C⁻¹) → FCert h K C A →
    ∃ (M : Fin (nf S) → Mat (nn S) E) (u : Fin (nf S) → Mat D K),
      (List.ofFn M).prod = A ∧ ∀ i, Unip c (u i) ∧ M i ^ p = 1 ∧
        ∀ A', Rec hv A' (C * (u i).map (algebraMap K E) * C⁻¹) → A' ^ zk S = M i ^ zk S

theorem abs1_c0 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] [IsAlgClosed F]
    (hW : WeightModel.CW D K) (σ : F ≃+* F) (hF : Shared.Gen.Frob σ) (f : K →+* F)
    (hf : ∀ a, σ (f a) = f a) (hsurj : ∀ a, σ a = a → ∃ b, f b = a) {c : Bracket D K}
    (hc : IsSemisimple c) {C : Mat D F} (hC : IsUnit C) (hiso : Iso (c.map f) (cf h F) C)
    {A : Mat (nn S) F} {a : Mat D K} (hr : Rec hv A (C * a.map f * C⁻¹))
    (hcert : Cert h (twU σ.toRingHom C) A (A.map σ.toRingHom)) :
    ∃ l : Fin (nf S) → Vec D K,
      (List.ofFn fun i => nilExp (tm h F (C *ᵥ (f ∘ l i)))).prod = A ∧
      ∀ i, Unip c (nilExp (ad c (l i))) ∧ (nilExp (tm h F (C *ᵥ (f ∘ l i))) - 1) ^ nn S = 0 ∧
        ∀ A', Rec hv A' (C * (nilExp (ad c (l i))).map f * C⁻¹) →
          A' ^ zk S = nilExp (tm h F (C *ᵥ (f ∘ l i))) ^ zk S := by
  obtain ⟨C, rfl⟩ := hC
  rw [← cju_eq_inv] at hr
  rw [twU_eq] at hcert
  obtain ⟨l, hl, e⟩ := Rep.exists_fix' (X := dat S h) ((hv.isM F).ok hv) hv.hs hW σ hF f hf hsurj
    ⟨c, hc⟩ C hiso (g := (hr.ua.unit, hr.ub.unit)) (Rec.mem hr) _ rfl 1 fun ψ L h2 =>
      (congrArg ψ (pow_one _)).trans ((Cert.fix (hv.isM F) hv L h2 hcert).trans (pow_one _).symm)
  rw [pow_one] at e
  refine ⟨l, e, fun i => ⟨?_, ?_, fun A' r1 => ?_⟩⟩
  · have := LevelTheory.Loc.unip_E hc (pow_card_eq_zero (hl i).1) 1
    rwa [one_smul, LevelTheory.Loc.E, ex_eq_nilExp (hl i).1] at this
  · have h2 : IsNilpotent (tm h F ((C : Mat D F) *ᵥ (f ∘ l i))) := (hl i).2
    rw [← ex_eq_nilExp h2]
    exact LevelTheory.Loc.ex_sub_pow (pow_card_eq_zero h2)
  · rw [← cju_eq_inv, ← nilExp_map, cju_nilExp, ← ad_map, ← Iso.ad hiso] at r1
    have r2 := rec_of_mem (hv := hv) (hv.isM F) (Rep.E_mem0 (hl i).2)
    rw [Rep.coe_E_fst (hl i).2, Rep.coe_E_snd (hl i).2] at r2
    exact r2.pow_eq r1

theorem abs1'_up (T : UP2) :
    T.W.Ev fun n => ∀ c C A a, Abs1' hv (T.W.F n) (T.V.F n) (T.W.p n) c C A a := by
  refine ev_all fun c => ev_all fun C => ev_all fun A => ev_all fun a => ?_
  refine ev_imp.1 fun hc => ev_imp.1 fun hC => ev_imp.1 fun hiso => ev_imp.1 fun hr => ev_imp.1 fun hcert => ?_
  obtain ⟨l, e, hl⟩ := abs1_c0 (hv := hv)
    (WeightModel.cw_up (W := T.W) (Eventually.of_forall fun n => WeightModel.cw_of_finite D _ (T.W.p n)))
    T.σ UP2.frob T.F UP2.σ_F UP2.F_surj ((b_semi c).2 hc) ((m_unit (W := T.V)).2 (UP2.ev_iff.2 hC))
    (by rw [UP2.F_b, ← b_cf]; exact (m_iso (W := T.V) _ _ C).2 (UP2.ev_iff.2 hiso))
    (by rw [UP2.F_m, ← m_inv, ← m_mul, ← m_mul]; exact rec_up (W := T.V) (UP2.ev_iff.2 hr))
    (by rw [twU, σ_m, σ_m, ← m_inv, ← m_mul]; exact cert_up (W := T.V) (UP2.ev_iff.2 hcert))
  choose L hL using fun i => v_surj (l i)
  obtain rfl : l = fun i => T.W.v (L i) := funext fun i => (hL i).symm
  let M : Fin (nf S) → ∀ n, Mat (nn S) (T.V.F n) := fun i n =>
    nilExp (tm h _ (C n *ᵥ (T.f n ∘ L i n)))
  let u : Fin (nf S) → ∀ n, Mat D (T.W.F n) := fun i n => nilExp (ad (c n) (L i n))
  have eM : ∀ i, T.V.m _ (M i) = nilExp (tm h T.V.K (T.V.m D C *ᵥ (T.F ∘ T.W.v (L i)))) :=
    fun i => by rw [m_nilExp, m_tm, m_mulVec, UP2.F_v]
  have eu : ∀ i, T.W.m D (u i) = nilExp (ad (T.W.b c) (T.W.v (L i))) := fun i => by
    rw [m_nilExp, b_ad]
  have h1 : T.W.Ev fun n => (List.ofFn fun i => M i n).prod = A n :=
    UP2.ev_iff.1 ((m_eq (W := T.V)).1 (by rw [m_prod]; simp only [eM]; exact e))
  have h2 : T.W.Ev fun n => ∀ i, Unip (c n) (u i n) ∧ M i n ^ T.W.p n = 1 ∧
      ∀ A', Rec hv A' (C n * (u i n).map (T.f n) * (C n)⁻¹) → A' ^ zk S = M i n ^ zk S :=
    eventually_all.2 fun i => by
      obtain ⟨b1, b2, b3⟩ := hl i
      rw [← eu] at b1 b3
      rw [← eM] at b2 b3
      have a2 : T.W.Ev fun n => M i n ^ T.W.p n = 1 := by
        rw [← m_one' (W := T.V), ← m_sub, ← m_pow, m_zero] at b2
        filter_upwards [UP2.ev_iff.1 b2, T.W.ev_gt (nn S)] with n h1 h2
        have : CharP (T.V.F n) (T.W.p n) := charP_of_injective_algebraMap (T.f n).injective _
        exact LevelTheory.Loc.pow_p_of_nil h2.le h1
      have a3 : T.W.Ev fun n => ∀ A', Rec hv A' (C n * (u i n).map (T.f n) * (C n)⁻¹) →
          A' ^ zk S = M i n ^ zk S := ev_all fun A' => ev_imp.1 fun r => UP2.ev_iff.1 ((m_eq (W := T.V)).1 (by
        rw [m_pow, m_pow]
        refine b3 _ ?_
        rw [UP2.F_m, ← m_inv, ← m_mul, ← m_mul]; exact rec_up (W := T.V) (UP2.ev_iff.2 r)))
      exact ((unip_iff c _).1 b1).and (a2.and a3)
  filter_upwards [h1, h2] with n h1 h2
  exact ⟨fun i => M i n, fun i => u i n, h1, h2⟩

theorem large_abs1 (hv : Vld h) : Large fun K _ p => Finite K → p.Prime →
    Abs1 hv K ∧ Det hv (AlgebraicClosure K) := by
  refine (Large.and (large_of_up2 (P := fun K _ E _ _ p =>
    (∀ c C A a, Abs1' hv K E p c C A a) ∧ Det hv E) fun T => Eventually.and (abs1'_up (hv := hv) T)
    ((UP2.ev_iff (T := T)).1 (ev_all fun Z => ev_imp.1 fun r => ev_imp.1 fun H => m_one.1
      (det_c0 hv _ (by rw [← m_one']; exact rec_up r) fun i => by
        obtain ⟨M, hM⟩ := ev_ex (H.mono fun _ H => H i)
        exact ⟨_, nz_up (hM.mono fun _ H => H.1), by
          rw [← m_mul, m_eq]; exact hM.mono fun _ H => H.2⟩)))) (Large.gt (zk S))).mono
    fun K _ p _ ⟨H1, H2⟩ hfin hp => ⟨fun c hc C hC H hH A a hr hcert => ?_, (H1 hfin hp).2⟩
  rw [cju_eq_inv] at hr
  obtain ⟨M, u, e1, hM⟩ := (H1 hfin hp).1 c C A a hc C.isUnit hC hr hcert
  rw [← e1]
  refine list_prod_mem' fun i => ?_
  obtain ⟨A', hA', r⟩ := hH _ (hM i).1
  rw [cju_eq_inv] at r
  exact mem_of_pow_mem hp (zk_pos S) H2 (hM i).2.1 ((hM i).2.2 A' r ▸ pow_mem hA' _)

end Tr

/-- **Absorption in large characteristic**, uniformly in the root system. -/
theorem exists_abs1 (D : ℕ) : ∃ p₀ : ℕ, ∀ (S : RSys) (h : S.r + S.m = D) (hv : Vld h),
    WeightModel.HW.Sm S → ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p],
      p₀ < p → Abs1 hv K ∧ Det hv (AlgebraicClosure K) := by
  classical
  let P : RSys → Prop := fun S => ∃ h : S.r + S.m = D, Vld h
  let t : RSys → ℕ := fun S => if hS : P S then (large_abs1 hS.2).choose else 0
  obtain ⟨p₀, hp₀⟩ := WeightModel.HW.exists_boundS D t
  refine ⟨p₀, fun S h hv hsm K _ _ p hp _ hlt => ?_⟩
  have hS : P S := ⟨h, hv⟩
  exact (large_abs1 hS.2).choose_spec K p
    ((show t S = _ from dif_pos hS) ▸ (hp₀ S h.le hsm).trans_lt hlt) inferInstance hp.out

end

end LieArith.Cv
