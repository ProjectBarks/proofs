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

public import HomologyGrowth.CheapRebuilding.Comb2

@[expose] public section

/-!
# Restriction and induction along transversals
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
variable {B C I J Ω : Type} {G H : Type} [Group G] [Group H]

/-- Transport of domination along a bijection of bases. -/
theorem Dom.equiv {deg : B → ℕ} {d : Mp B B} {deg' : C → ℕ}
    {d' : Mp C C} {k : ℕ} {R : ℝ} {M : ℕ} (e : B ≃ C) (hdeg : ∀ b, deg' (e b) = deg b)
    (hd : ∀ b, d' (bs (e b)) = push e (d (bs b))) (H : Dom deg' d' k R M) :
    Dom deg d k R (1 + 1 * (M * 1) + M * 1 + 1 * M + M) := by
  have h1 : ∀ c, d' (push e c) = push e (d c) := fun c => by
    have : d' ∘ₗ push e = push e ∘ₗ d := mp_ext fun b => by simpa using hd b
    exact LinearMap.congr_fun this c
  refine H.transfer (f := push e) (g := push e.symm) (h := 0) ⟨filt_push _ fun b => by simp [hdeg],
    fun c _ => h1 c⟩ ⟨filt_push _ fun c => by simp [← hdeg], fun c _ => ?_⟩
    (fun c _ => by simp [push_push_inv]) Filt.zero (fun b _ => bd_push _ b)
    (fun b _ => bd_push _ b) (fun _ _ => by simp)
  obtain ⟨c, rfl⟩ : ∃ c', push e c' = c := ⟨push e.symm c, push_push_inv e.symm c⟩
  rw [h1, push_push_inv, push_push_inv]

/-- A decomposition `G = φ(H) · J`. -/
structure Trav (φ : H →* G) (J : Type) where
  e : H × J ≃ G
  mul : ∀ h h' j, e (h * h', j) = φ h * e (h', j)

namespace Trav
variable {φ : H →* G} (τ : Trav φ J)

def t (j : J) : G := τ.e (1, j)

theorem e_eq (h : H) (j : J) : τ.e (h, j) = φ h * τ.t j := by
  rw [t, ← τ.mul, mul_one]

theorem symm_mul (h : H) (g : G) : τ.e.symm (φ h * g) = (h * (τ.e.symm g).1, (τ.e.symm g).2) := by
  rw [Equiv.symm_apply_eq, τ.mul, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The point of the induced set represented by `(g, ω)`. -/
def pt (A : Act H Ω) (g : G) (ω : Ω) : J × Ω := ((τ.e.symm g).2, A.sm (τ.e.symm g).1⁻¹ ω)

theorem pt_e (A : Act H Ω) (h : H) (j : J) (ω : Ω) : τ.pt A (τ.e (h, j)) ω = (j, A.sm h⁻¹ ω) := by
  simp [pt]

theorem pt_mul (A : Act H Ω) (h : H) (g : G) (ω : Ω) :
    τ.pt A (φ h * g) ω = τ.pt A g (A.sm h⁻¹ ω) := by
  simp [pt, symm_mul, A.mul]

theorem pt_rep (A : Act H Ω) (g k : G) (ω : Ω) :
    τ.pt A (τ.t (τ.pt A g ω).1 * k) (τ.pt A g ω).2 = τ.pt A (g * k) ω := by
  obtain ⟨⟨h, j⟩, rfl⟩ := τ.e.surjective g
  rw [pt_e, e_eq, mul_assoc, pt_mul]

/-- The induced `G`-set. -/
def ind (A : Act H Ω) : Act G (J × Ω) where
  sm g x := τ.pt A (τ.t x.1 * g⁻¹) x.2
  one x := by simp [t, pt_e, A.one]
  mul g k x := by simp only [pt_rep, mul_inv_rev, mul_assoc]

theorem ind_inv (A : Act H Ω) (g : G) (j : J) (ω : Ω) :
    (τ.ind A).sm g⁻¹ (j, ω) = τ.pt A (τ.t j * g) ω := by
  change τ.pt A (τ.t j * g⁻¹⁻¹) ω = _; rw [inv_inv]

def eI (I : Type) : H × (J × I) ≃ G × I where
  toFun x := (τ.e (x.1, x.2.1), x.2.2)
  invFun x := ((τ.e.symm x.1).1, (τ.e.symm x.1).2, x.2)
  left_inv x := by simp
  right_inv x := by simp

def eO (Ω I : Type) : Ω × (J × I) ≃ (J × Ω) × I where
  toFun x := ((x.2.1, x.1), x.2.2)
  invFun x := (x.1.2, x.1.1, x.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem eI_sm (h : H) (x : H × (J × I)) :
    τ.eI I ((Act.free H _).sm h x) = (Act.free G I).sm (φ h) (τ.eI I x) := by
  simp [eI, Act.free, τ.mul]

/-- The restricted differential. -/
def d (d : Mp (G × I) (G × I)) : Mp (H × (J × I)) (H × (J × I)) :=
  push (τ.eI I).symm ∘ₗ d ∘ₗ push (τ.eI I)

theorem push_d (d : Mp (G × I) (G × I)) (c : Ch (H × (J × I))) :
    push (τ.eI I) (τ.d d c) = d (push (τ.eI I) c) := push_push_inv (τ.eI I).symm _

theorem fc {deg : I → ℕ} {d : Mp (G × I) (G × I)} (hI : FC G I deg d) :
    FC H (J × I) (fun x => deg x.2) (τ.d d) := by
  refine ⟨fun h c => push_inj (τ.eI I).injective ?_, fun x => ?_, fun c => ?_⟩
  · have e : ∀ c, push (τ.eI I) ((Act.free H _).L h c) =
        (Act.free G I).L (φ h) (push (τ.eI I) c) :=
      eqv_push (A := Act.free H _) (A' := (Act.free G I).res φ) _ (τ.eI_sm) h
    rw [push_d, e, e, push_d, hI.eqv]
  · change Supp _ (push (τ.eI I).symm (d (push (τ.eI I) (bs x))))
    rw [push_single]
    exact supp_push _ (hI.cx.sh _) fun _ h => h
  · simp only [Trav.d, LinearMap.comp_apply]
    rw [show ∀ c, push (τ.eI I) (push (τ.eI I).symm c) = c from push_push_inv (τ.eI I).symm,
      hI.cx.sq, map_zero]

theorem ev_d (A : Act H Ω) {d : Mp (G × I) (G × I)} (hd : Eqv (Act.free G I) (Act.free G I) d)
    (x : Ω × (J × I)) :
    evM (τ.ind A) d (bs (eO Ω I x)) = push (eO Ω I) (evM A (τ.d d) (bs x)) := by
  obtain ⟨ω, j, i⟩ := x
  change evM (τ.ind A) d (bs ((j, ω), i)) = _
  rw [evM_bs, evM_bs]
  change _ = push _ (ev A ω (push (τ.eI I).symm (d (push (τ.eI I) (bs (1, j, i))))))
  have : τ.eI I (1, j, i) = (Act.free G I).sm (τ.t j) (1, i) := by simp [eI, t, Act.free]
  rw [push_single, this, hd.bs]
  unfold ev Act.L
  rw [push_push, push_push, push_push]
  refine congrArg (fun F => push F (d (bs (1, i)))) (funext fun y => ?_)
  obtain ⟨g, i'⟩ := y
  simp [eO, eI, Act.free, ind_inv, Trav.pt]

theorem fix_pow {X G : Type} [Group G] (A : Act G X) {g : G} {x : X} (h : A.sm g x = x) (n : ℕ) :
    A.sm (g ^ n) x = x := by
  induction n with
  | zero => simp [A.one]
  | succ n ih => rw [pow_succ, A.mul, h, ih]

variable [Fintype J] {m : ℕ} (hm : ∀ g : G, ∀ j, ∃ h, φ h * τ.t j = τ.t j * g ^ m)

/-- The element of `H` induced by `g ^ m` at `j`. -/
def δ (g : G) (j : J) : H := (hm g j).choose

theorem δ_spec (g : G) (j : J) : φ (τ.δ hm g j) * τ.t j = τ.t j * g ^ m := (hm g j).choose_spec

theorem δ_pow (g : G) (j : J) (k : ℕ) : φ (τ.δ hm g j ^ k) * τ.t j = τ.t j * (g ^ m) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', map_mul, mul_assoc, ih, ← mul_assoc, δ_spec, mul_assoc]

theorem δ_inf (hm0 : 0 < m) {g : G} (hg : ¬ IsOfFinOrder g) (j : J) :
    ¬ IsOfFinOrder (τ.δ hm g j) := fun h => hg (by
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have := τ.δ_pow hm g j k
  rw [e, map_one, one_mul, ← pow_mul] at this
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨m * k, Nat.mul_pos hm0 hk,
    mul_left_cancel (this.symm.trans (mul_one _).symm)⟩)

theorem beta_ind [Fintype Ω] (W : Finset G) (A : Act H Ω) (T : ℕ) :
    beta W (τ.ind A) T ≤ (Fintype.card J * (W.card + 1) : ℝ) *
      beta (W.biUnion fun g => Finset.univ.image (τ.δ hm g)) A T := by
  set W' := W.biUnion fun g => Finset.univ.image (τ.δ hm g) with hW'
  set S := ∑ δ ∈ W', ((Finset.univ.filter (Short A δ T)).card : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have key : ∀ g ∈ W, ((Finset.univ.filter (Short (τ.ind A) g T)).card : ℝ) ≤
      Fintype.card J * S := fun g hg => by
    have sub : Finset.univ.filter (Short (τ.ind A) g T) ⊆
        Finset.univ.biUnion fun j => (Finset.univ.filter (Short A (τ.δ hm g j) T)).image
          fun ω => (j, ω) := by
      rintro ⟨j, ω⟩ hx
      obtain ⟨k, hk, hkT, e⟩ := (Finset.mem_filter.1 hx).2
      refine Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, k, hk, hkT, ?_⟩)⟩
      have e1 := fix_pow (τ.ind A) e m
      have e' : (τ.ind A).sm ((g ^ m) ^ k)⁻¹ (j, ω) = (j, ω) := by
        rw [← pow_mul, mul_comm m, pow_mul]
        conv_lhs => rw [← e1]
        exact (τ.ind A).sm_inv' _ _
      rw [ind_inv, ← δ_pow τ hm, ← e_eq, pt_e] at e'
      have e2 : A.sm (τ.δ hm g j ^ k)⁻¹ ω = ω := congrArg Prod.snd e'
      conv_lhs => rw [← e2]
      exact A.sm_inv _ _
    refine (Nat.cast_le.2 ((Finset.card_le_card sub).trans Finset.card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _j : J, S := Finset.sum_le_sum fun j _ => (Nat.cast_le.2 Finset.card_image_le).trans
          (Finset.single_le_sum (f := fun δ => ((Finset.univ.filter (Short A δ T)).card : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_biUnion.2 ⟨g, hg,
              Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))
      _ = _ := by simp
  have h1 := Finset.sum_le_sum key
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  unfold beta
  rw [Fintype.card_prod, Nat.cast_mul]
  change _ ≤ _ * (_ + S)
  have h0 : (0 : ℝ) ≤ Fintype.card Ω / T := by positivity
  have h2 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have h4 := mul_nonneg (mul_nonneg h2 h3) h0
  have h5 := mul_nonneg h2 hS0
  rw [mul_div_assoc]
  nlinarith

include hm in
theorem cheap [Finite I] (hm0 : 0 < m) {deg : I → ℕ} {d : Mp (G × I) (G × I)}
    (hI : FC G I deg d) {K : ℕ} (Hc : CheapF deg d K) :
    CheapF (fun x : J × I => deg x.2) (τ.d d) K := by
  obtain ⟨W, hW, κ, hκ, e, Hc⟩ := Hc
  have p := PolyB.pow e
  have o := PolyB.const 1
  refine CheapF.intro (W.biUnion fun g => Finset.univ.image (τ.δ hm g)) (fun δ hδ => ?_)
    (κ * (Fintype.card J * (W.card + 1) : ℝ)) (by positivity) _
    ((((o.add (o.mul (p.mul o))).add (p.mul o)).add (o.mul p)).add p) fun T hT Ω _ A => ?_
  · obtain ⟨g, hg, h⟩ := Finset.mem_biUnion.1 hδ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact τ.δ_inf hm hm0 (hW g hg) j
  have hM := Hc T hT
  refine (Dom.equiv (eO Ω I) (fun _ => rfl) (τ.ev_d A hI.eqv)
    (hM _ (τ.ind A))).mono ?_ le_rfl
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (τ.beta_ind hm W A T) hκ
end Trav

namespace Cx

theorem CheapAt.res [Fintype J] {φ : H →* G} (hφ : Function.Injective φ) (τ : Trav φ J) {m : ℕ}
    (hm0 : 0 < m) (hm : ∀ g : G, ∀ j, ∃ h, φ h * τ.t j = τ.t j * g ^ m) {K : ℕ}
    (Hc : CheapAt G K) : CheapAt H K := by
  obtain ⟨X, n, hn, hX, hc⟩ := Hc
  have : Finite X.A.Orb := hX.fin
  have hR : (X.res φ).Res n := hX.res φ hφ (fin_res φ hX.fin τ.t fun g => by
    obtain ⟨⟨h, j⟩, rfl⟩ := τ.e.surjective g
    exact ⟨j, h, τ.e_eq h j⟩)
  refine ⟨_, n, hn, hR, Cheap.of_pres hR.good hR.free hR.fin (τ.fc (fc hX.good hX.free))
    (fun x => Pos.cell (X := X) (τ.eI _ x)) ((Pos.cell_inj hX.free).comp (τ.eI _).injective)
    (fun h x => by rw [τ.eI_sm, Pos.cell_sm]; rfl) (fun x => Pos.cell_deg hX.good _)
    (fun x => x.2.2) (fun b hb => ?_) (fun x => ?_) (τ.cheap hm hm0 (fc hX.good hX.free) hc)⟩
  · obtain ⟨y, rfl⟩ := Pos.exists_cell hX.good hb
    exact ⟨(τ.eI _).symm y, by simp⟩
  · let e : H × (J × X.Pos) → X.B := Pos.cell ∘ τ.eI _
    change (X.res φ).co (push e _) = (X.res φ).co (X.d (bs (e x)))
    have : ∀ c, push e c = X.unco (push (τ.eI _) c) := fun c => (push_push _ _ c).symm
    rw [this, τ.push_d, dF_eq hX.good hX.free, show bs (e x) = push e (bs x) from (push_single ..).symm, this]
    generalize X.d (X.unco (push (τ.eI _) (bs x))) = c
    refine mp_apply_ext (f := (X.res φ).co ∘ₗ X.unco ∘ₗ X.co) (g := (X.res φ).co) (fun b => ?_) c
    simp only [LinearMap.comp_apply]
    by_cases hb : X.deg b = 0
    · have h0 := (hm_bs X.deg b).cast hb
      rw [co_zero hX.good h0, co_zero hR.good h0]; simp
    · rw [unco_co hX.good (Supp.single (p := fun b => X.deg b ≠ 0) hb 1)]

/-- A transversal for a subgroup. -/
def travSub (K : Subgroup G) : Trav K.subtype (G ⧸ K) where
  e := { toFun := fun x => x.1 * x.2.out⁻¹
         invFun := fun g => (⟨g * ((g⁻¹ : G) : G ⧸ K).out, by
           obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K g⁻¹
           rw [e]; simp⟩, ((g⁻¹ : G) : G ⧸ K))
         left_inv := fun ⟨k, q⟩ => by
           have : (((k * q.out⁻¹)⁻¹ : G) : G ⧸ K) = q := by
             rw [mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem _ (K.inv_mem k.2),
               QuotientGroup.out_eq']
           simp only [this, Prod.mk.injEq, and_true]
           ext; simp
         right_inv := fun g => by simp }
  mul h h' j := by simp [mul_assoc]

theorem travSub_pow (K : Subgroup G) (g : G) (j : G ⧸ K) :
    ∃ h, K.subtype h * (travSub K).t j = (travSub K).t j * g ^ K.normalCore.index := by
  set t := (travSub K).t j
  refine ⟨⟨t * g ^ K.normalCore.index * t⁻¹, K.normalCore_le
    (K.normalCore_normal.conj_mem _ (K.normalCore.pow_index_mem g) t)⟩, by simp⟩

def travIso (e : G ≃* H) : Trav e.symm.toMonoidHom Unit where
  e := (Equiv.prodPUnit H).trans e.symm.toEquiv
  mul h h' j := by simp

theorem ChG.iso (e : G ≃* H) {w : ℕ} (h : ChG G w) : ChG H w :=
  h.imp id fun h => ⟨FP.iso e h.1, fun k h1 h2 => (h.2 k h1 h2).res (φ := e.symm.toMonoidHom)
    e.symm.injective (travIso e) Nat.one_pos fun g j => ⟨e g, by simp [Trav.t, travIso]⟩⟩

theorem ChG.sub (K : Subgroup G) [K.FiniteIndex] {w : ℕ} (h : ChG G w) : ChG K w :=
  have := Fintype.ofFinite (G ⧸ K)
  h.imp id fun h => ⟨FP.sub K h.1, fun k h1 h2 => (h.2 k h1 h2).res K.subtype_injective
    (travSub K) (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (travSub_pow K)⟩

end Cx

end
end CheapRebuilding
