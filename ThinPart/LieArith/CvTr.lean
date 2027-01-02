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

public import ThinPart.LieArith.CvFix
public import ThinPart.LieArith.CvUp
public import ThinPart.WeightModel.Coef

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Absorption in large characteristic for the fixed rational model -/

open LevelTheory.Loc (UP Large large_of_up ev_all ev_ex Unip)
open LevelTheory.Loc.UP Filter
open WeightModel.HW (Vld nn bk tm mdl ixOf cq dat bd mem_bd mq IsM)

theorem ex_eq_nilExp {F : Type} [Field F] [CharZero F] {m : ℕ} {A : Mat m F} (h : IsNilpotent A) :
    LevelTheory.Loc.ex A = nilExp A := by
  rw [LevelTheory.Loc.ex_eq (pow_card_eq_zero h), nilExp_eq h]

/-- A matrix of prime order `p` is a power of its `k`-th power for `0 < k < p`. -/
theorem mem_of_pow_mem {M : Type} [Monoid M] {H : Submonoid M} {x : M} {p k : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hkp : k < p) (hx : x ^ p = 1) (h : x ^ k ∈ H) : x ∈ H := by
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : (k : ZMod p) ≠ 0 := fun e =>
    absurd (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).1 e)) (not_le.2 hkp)
  have : k * ((k : ZMod p)⁻¹).val ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simp [hk0]
  rw [← pow_one x, ← pow_eq_pow_of_modEq this hx, pow_mul]
  exact pow_mem h _

section Mod
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D}

variable (h) in
/-- The bracket of the model over any field. -/
def cf (F : Type) [Field F] : Bracket D F := (cq h).map (Rat.cast : ℚ → F)

variable (h) in
/-- The integral positive vector with coordinates `a`. -/
abbrev nv (F : Type) [Field F] (a : Fin D → ℕ) : Vec D F := posV (dat S h) fun i => a i

theorem tm_map {F F' : Type} [Field F] [Field F'] (f : F →+* F') (x : Vec D F) :
    (tm h F x).map f = tm h F' (f ∘ x) := by
  rw [WeightModel.HW.tm_apply, WeightModel.HW.tm_apply]
  ext i j
  simp [Matrix.sum_apply]

theorem nv_map {F F' : Type} [Field F] [Field F'] (f : F →+* F') (a : Fin D → ℕ) :
    f ∘ nv h F a = nv h F' a := funext fun i => by
  simp only [nv, posV, Function.comp_apply]; split_ifs <;> simp

theorem cf_map {F F' : Type} [Field F] [Field F'] (f : F →+* F') : (cf h F).map f = cf h F' := by
  funext i j l; exact map_ratCast f _

variable (hv : Vld h)

/-- The equations recognizing elements of the group of the model. -/
structure Rec {F : Type} [Field F] (A : Mat (nn S) F) (B : Mat D F) : Prop where
  ua : IsUnit A
  ub : IsUnit B
  bd : ∀ p q, bk S p ≠ bk S q → A p q = 0
  act : ∀ i, A * tm h F (Pi.single i 1) = tm h F (B *ᵥ Pi.single i 1) * A
  idn : ∀ a, (hv.coef F).Idn (nilExp (tm h F (nv h F a)) * A) (nilExp (ad (cf h F) (nv h F a)) * B)

variable {hv}

theorem Rec.map {F F' : Type} [Field F] [Field F'] (f : F →+* F') {A : Mat (nn S) F}
    {B : Mat D F} (r : Rec hv A B) : Rec hv (A.map f) (B.map f) where
  ua := r.ua.map f.mapMatrix
  ub := r.ub.map f.mapMatrix
  bd p q e := by rw [map_apply, r.bd p q e, map_zero]
  act i := by
    rw [← comp_single f, map_mv, ← tm_map, ← tm_map, ← Matrix.map_mul, ← Matrix.map_mul, r.act]
  idn a := by
    have := Coef.Idn.map _ f (r.idn a)
    rwa [hv.coef_map, Matrix.map_mul, Matrix.map_mul, ← nilExp_map, ← nilExp_map, tm_map,
      ← ad_map, cf_map, nv_map] at this

section C0
variable {F : Type} [Field F] [CharZero F] {P : Rep (dat S h) F}

theorem nil_nv (a : Fin D → ℕ) : P.Nil (nv h F a) := P.nil_of_upV (upV_posV _ _)

theorem rec_of_mem (hP : IsM P) {g : Pr (dat S h) F} (hg : g ∈ P.G0) : Rec hv (g.1 : Mat (nn S) F) (g.2 : Mat D F) where
  ua := g.1.isUnit
  ub := g.2.isUnit
  bd := mem_bd.1 (hP.mem_bdG hg).1
  act i := by rw [← hP]; exact (cju_eq_iff _).1 (Rep.τ_ac (Rep.G0_le_Nrm hg) _).symm
  idn a := by
    have := (hP.ok hv).idn hv.hs (mul_mem (Rep.U_le_G0 _ (Rep.E_mem_U (upV_posV _ fun i => (a i : F)))) hg)
    rw [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Units.val_mul, Rep.coe_E_fst (nil_nv a),
      Rep.coe_E_snd (nil_nv a), hP, hP.c_eq hv.tg] at this
    exact this

theorem Rec.mem [IsAlgClosed F] {g : Pr (dat S h) F} (r : Rec hv (g.1 : Mat (nn S) F) (g.2 : Mat D F)) :
    g ∈ (hv.RM F).G0 := by
  refine ((hv.isM F).ok hv).mem_of_idn (X := dat S h) hv.hs (fun x => ((cju_eq_iff _).2 ?_).symm) (mem_bd.2 r.bd)
    fun a => ?_
  · change (g.1 : Mat (nn S) F) * tm h F x = tm h F ((g.2 : Mat D F) *ᵥ x) * g.1
    rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, mul_sum, sum_mul, mul_smul_comm,
      smul_mul_assoc, r.act]
  · rw [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Units.val_mul, Rep.coe_E_fst (nil_nv a),
      Rep.coe_E_snd (nil_nv a)]
    exact r.idn a

theorem Rec.pow_eq [IsAlgClosed F] {A A' : Mat (nn S) F} {B : Mat D F} (r : Rec hv A B)
    (r' : Rec hv A' B) : A' ^ zk S = A ^ zk S :=
  congrArg (fun g : Pr (dat S h) F => (g.1 : Mat (nn S) F))
    (((hv.isM F).ok hv).pow_eq (X := dat S h) hv.hs (g := (r.ua.unit, r.ub.unit)) (g' := (r'.ua.unit, r.ub.unit))
      (Rec.mem r) (Rec.mem r') rfl)

theorem Iso.ad {c c' : Bracket D F} {C : (Mat D F)ˣ} (hC : Iso c c' C) (x : Vec D F) :
    ad c' ((C : Mat D F) *ᵥ x) = cju C (ad c x) :=
  ((cju_eq_iff _).2 (mat_ext' fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mulVec, ad_mulVec]; exact hC _ _)).symm

end C0

/-! ### Transfer -/

section Up
variable {W : UP}

theorem m_mq {m : ℕ} (A : Mat m ℚ) : W.m m (fun n => mq (W.F n) A) = mq W.K A :=
  Matrix.ext fun _ _ => π_rat _

theorem m_tm (x : ∀ n, Vec D (W.F n)) : W.m _ (fun n => tm h (W.F n) (x n)) = tm h W.K (W.v x) := by
  simp only [WeightModel.HW.tm_apply, m_sum, m_smul, m_mq]; rfl

theorem b_cf : W.b (fun n => cf h (W.F n)) = cf h W.K := by
  funext i j l; exact π_rat _

theorem v_nv (a : Fin D → ℕ) : W.v (fun n => nv h (W.F n) a) = nv h W.K a := funext fun i => by
  simp only [v_apply, nv, posV]; split_ifs
  · exact π_natCast _
  · exact map_zero _

theorem idn_up (A : ∀ n, Mat (nn S) (W.F n)) (B : ∀ n, Mat D (W.F n))
    (hi : W.Ev fun n => (hv.coef (W.F n)).Idn (A n) (B n)) :
    (hv.coef W.K).Idn (W.m _ A) (W.m _ B) := by
  let Q := hv.coef (∀ n, W.F n)
  have key : ∀ u v : ∀ n, W.F n, (W.Ev fun n => Pi.evalRingHom W.F n u = Pi.evalRingHom W.F n v) →
      W.π u = W.π v := fun _ _ => eq_iff.2
  simp only [← hv.coef_map (Pi.evalRingHom W.F _)] at hi
  change W.Ev fun n => (Q.map (Pi.evalRingHom W.F n)).Idn ((pm A).map (Pi.evalRingHom W.F n))
    ((pm B).map (Pi.evalRingHom W.F n)) at hi
  simp only [Coef.Idn, funext (Q.f_map _ (pm A)), Coef.mp_map, Coef.ψ0, Coef.ψj, mnr_map,
    ← map_mul, ← map_prod, ← map_pow] at hi
  rw [← hv.coef_map W.π]
  change (Q.map W.π).Idn ((pm A).map W.π) ((pm B).map W.π)
  simp only [Coef.Idn, funext (Q.f_map _ (pm A)), Coef.mp_map, Coef.ψ0, Coef.ψj, mnr_map,
    ← map_mul, ← map_prod, ← map_pow]
  exact ⟨key _ _ (hi.mono fun _ h => h.1), fun j => key _ _ (hi.mono fun _ h => h.2 j)⟩

theorem rec_up {A : ∀ n, Mat (nn S) (W.F n)} {B : ∀ n, Mat D (W.F n)}
    (r : W.Ev fun n => Rec hv (A n) (B n)) : Rec hv (W.m _ A) (W.m _ B) where
  ua := m_unit.2 (r.mono fun _ h => h.ua)
  ub := m_unit.2 (r.mono fun _ h => h.ub)
  bd p q e := zero_iff.2 (r.mono fun _ h => h.bd p q e)
  act i := by
    rw [← v_single, ← m_mulVec, ← m_tm, ← m_tm, ← m_mul, ← m_mul, m_eq]
    exact r.mono fun _ h => h.act i
  idn a := by
    rw [← v_nv, ← m_tm, ← b_cf, ← b_ad, ← m_nilExp, ← m_nilExp, ← m_mul, ← m_mul]
    exact idn_up _ _ (r.mono fun _ h => h.idn a)

end Up

variable (hv) in
/-- **Absorption.** A monoid containing, over every unipotent automorphism defined over `K`,
some recognized matrix contains the `e`-th powers of all recognized matrices whose adjoint
image is defined over `K`. -/
def Abs (K : Type) [Field K] (e : ℕ) : Prop :=
  ∀ c : Bracket D K, IsSemisimple c → ∀ C : (Mat D (AlgebraicClosure K))ˣ,
    Iso (c.map (algebraMap K (AlgebraicClosure K))) (cf h _) C →
    ∀ H : Submonoid (Mat (nn S) (AlgebraicClosure K)),
    (∀ u, Unip c u → ∃ A ∈ H, Rec hv A (cju C (u.map (algebraMap K (AlgebraicClosure K))))) →
    ∀ A (a : Mat D K), Rec hv A (cju C (a.map (algebraMap K (AlgebraicClosure K)))) → A ^ e ∈ H

theorem cju_eq_inv {F : Type} [Field F] {m : ℕ} (C : (Mat m F)ˣ) (A : Mat m F) :
    cju C A = C * A * (C : Mat m F)⁻¹ := by rw [cju, coe_units_inv]


theorem list_prod_mem' {M : Type} [Monoid M] {H : Submonoid M} {k : ℕ} {f : Fin k → M}
    (hf : ∀ i, f i ∈ H) : (List.ofFn f).prod ∈ H :=
  H.list_prod_mem fun _ hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact hf i

/-- The statement transferred in each component. -/
def Abs' (hv : Vld h) (K : Type) [Field K] (E : Type) [Field E] [Algebra K E] (p : ℕ)
    (c : Bracket D K) (C : Mat D E) (A : Mat (nn S) E) (a : Mat D K) : Prop :=
  IsSemisimple c → IsUnit C → Iso (c.map (algebraMap K E)) (cf h E) C →
    Rec hv A (C * a.map (algebraMap K E) * C⁻¹) →
    ∃ (M : Fin (nf S) → Mat (nn S) E) (u : Fin (nf S) → Mat D K),
      (List.ofFn M).prod = A ^ zk S ∧ ∀ i, Unip c (u i) ∧ M i ^ p = 1 ∧
        ∀ A', Rec hv A' (C * (u i).map (algebraMap K E) * C⁻¹) → A' ^ zk S = M i ^ zk S

/-- The factors in characteristic zero. -/
theorem abs_c0 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] [IsAlgClosed F]
    (hW : WeightModel.CW D K) (σ : F ≃+* F) (hF : Shared.Gen.Frob σ) (f : K →+* F)
    (hf : ∀ a, σ (f a) = f a) (hsurj : ∀ a, σ a = a → ∃ b, f b = a) {c : Bracket D K}
    (hc : IsSemisimple c) {C : Mat D F} (hC : IsUnit C) (hiso : Iso (c.map f) (cf h F) C)
    {A : Mat (nn S) F} {a : Mat D K} (hr : Rec hv A (C * a.map f * C⁻¹)) :
    ∃ l : Fin (nf S) → Vec D K,
      (List.ofFn fun i => nilExp (tm h F (C *ᵥ (f ∘ l i)))).prod = A ^ zk S ∧
      ∀ i, Unip c (nilExp (ad c (l i))) ∧ (nilExp (tm h F (C *ᵥ (f ∘ l i))) - 1) ^ nn S = 0 ∧
        ∀ A', Rec hv A' (C * (nilExp (ad c (l i))).map f * C⁻¹) →
          A' ^ zk S = nilExp (tm h F (C *ᵥ (f ∘ l i))) ^ zk S := by
  obtain ⟨C, rfl⟩ := hC
  rw [← cju_eq_inv] at hr
  obtain ⟨l, hl, e⟩ := Rep.exists_fix (X := dat S h) ((hv.isM F).ok hv) hv.hs hW σ hF f hf hsurj
    ⟨c, hc⟩ C hiso (g := (hr.ua.unit, hr.ub.unit)) (Rec.mem hr) _ rfl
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

theorem abs'_up (T : UP2) :
    T.W.Ev fun n => ∀ c C A a, Abs' hv (T.W.F n) (T.V.F n) (T.W.p n) c C A a := by
  refine ev_all fun c => ev_all fun C => ev_all fun A => ev_all fun a => ?_
  refine ev_imp.1 fun hc => ev_imp.1 fun hC => ev_imp.1 fun hiso => ev_imp.1 fun hr => ?_
  obtain ⟨l, e, hl⟩ := abs_c0 (hv := hv)
    (WeightModel.cw_up (W := T.W) (Eventually.of_forall fun n => WeightModel.cw_of_finite D _ (T.W.p n)))
    T.σ UP2.frob T.F UP2.σ_F UP2.F_surj ((b_semi c).2 hc) ((m_unit (W := T.V)).2 (UP2.ev_iff.2 hC))
    (by rw [UP2.F_b, ← b_cf]; exact (m_iso (W := T.V) _ _ C).2 (UP2.ev_iff.2 hiso))
    (by rw [UP2.F_m, ← m_inv, ← m_mul, ← m_mul]; exact rec_up (W := T.V) (UP2.ev_iff.2 hr))
  choose L hL using fun i => v_surj (l i)
  obtain rfl : l = fun i => T.W.v (L i) := funext fun i => (hL i).symm
  let M : Fin (nf S) → ∀ n, Mat (nn S) (T.V.F n) := fun i n =>
    nilExp (tm h _ (C n *ᵥ (T.f n ∘ L i n)))
  let u : Fin (nf S) → ∀ n, Mat D (T.W.F n) := fun i n => nilExp (ad (c n) (L i n))
  have eM : ∀ i, T.V.m _ (M i) = nilExp (tm h T.V.K (T.V.m D C *ᵥ (T.F ∘ T.W.v (L i)))) :=
    fun i => by rw [m_nilExp, m_tm, m_mulVec, UP2.F_v]
  have eu : ∀ i, T.W.m D (u i) = nilExp (ad (T.W.b c) (T.W.v (L i))) := fun i => by
    rw [m_nilExp, b_ad]
  have h1 : T.W.Ev fun n => (List.ofFn fun i => M i n).prod = A n ^ zk S :=
    UP2.ev_iff.1 ((m_eq (W := T.V)).1 (by rw [m_prod, m_pow]; simp only [eM]; exact e))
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

theorem large_abs (hv : Vld h) {e : ℕ} (he : zk S ∣ e) :
    Large fun K _ p => Finite K → p.Prime → Abs hv K e := by
  refine (Large.and (large_of_up2 (P := fun K _ E _ _ p => ∀ c C A a, Abs' hv K E p c C A a)
    (abs'_up (hv := hv))) (Large.gt (zk S))).mono
    fun K _ p _ ⟨H1, H2⟩ hfin hp c hc C hC H hH A a hr => ?_
  rw [cju_eq_inv] at hr
  obtain ⟨M, u, e1, hM⟩ := H1 hfin hp c C A a hc C.isUnit hC hr
  obtain ⟨k, rfl⟩ := he
  rw [pow_mul, ← e1]
  refine pow_mem (list_prod_mem' fun i => ?_) k
  obtain ⟨A', hA', r⟩ := hH _ (hM i).1
  rw [cju_eq_inv] at r
  exact mem_of_pow_mem hp (zk_pos S) H2 (hM i).2.1 ((hM i).2.2 A' r ▸ pow_mem hA' _)

end Mod

/-- **Absorption in large characteristic**, uniformly in the root system. -/
theorem exists_abs (D : ℕ) : ∃ e p₀ : ℕ, 0 < e ∧ ∀ (S : RSys) (h : S.r + S.m = D) (hv : Vld h),
    WeightModel.HW.Sm S → ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p],
      p₀ < p → Abs hv K e := by
  classical
  obtain ⟨N, hN⟩ := WeightModel.HW.exists_boundS D zk
  let P : RSys → Prop := fun S => ∃ h : S.r + S.m = D, Vld h
  let t : RSys → ℕ := fun S => if hS : P S then (large_abs hS.2 (dvd_refl (zk S))).choose else 0
  obtain ⟨p₀, hp₀⟩ := WeightModel.HW.exists_boundS D t
  refine ⟨N.factorial, p₀, N.factorial_pos, fun S h hv hsm K _ _ p hp _ hlt => ?_⟩
  have hS : P S := ⟨h, hv⟩
  have ht : t S = (large_abs hS.2 (dvd_refl (zk S))).choose := dif_pos hS
  intro c hc C hC H hH A a hr
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (zk_pos S) (hN S h.le hsm)
  rw [hk, pow_mul]
  exact pow_mem ((large_abs hS.2 (dvd_refl (zk S))).choose_spec K p
    ((ht ▸ hp₀ S h.le hsm).trans_lt hlt) inferInstance hp.out c hc C hC H hH A a hr) k

end

end LieArith.Cv
