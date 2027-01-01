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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Unr

/-! The norm index for ideles. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L]
attribute [local instance] algC

theorem ord_divU (P : Pl F K) (x y : Kˣ) :
    P.ord ((x / y : Kˣ) : K) = P.ord x - P.ord y := by
  rw [Units.val_div_eq_div_val, P.ord_div x.ne_zero y.ne_zero]

theorem ord_mulU (P : Pl F K) (x y : Kˣ) :
    P.ord ((x * y : Kˣ) : K) = P.ord x + P.ord y := by
  rw [Units.val_mul, P.ord_mul x.ne_zero y.ne_zero]

theorem ord_of_div_mem_cC {v : Pl F K} {e : ℕ} {x y : v.Completionˣ} (h : x / y ∈ cC v e) :
    (cp v).ord x = (cp v).ord y := by
  have := ord_of_mem_cong h (Finset.mem_singleton_self _)
  rwa [ord_divU, sub_eq_zero] at this

/-- A homomorphism defined through a relation. -/
theorem exists_hom_of_rel {G A Q : Type} [CommGroup G] [CommGroup A] [CommGroup Q]
    (R : G → A → Prop) (q : A →* Q) (hex : ∀ g, ∃ a, R g a)
    (hmul : ∀ g h a b, R g a → R h b → R (g * h) (a * b))
    (hwd : ∀ g a b, R g a → R g b → q a = q b) :
    ∃ φ : G →* Q, ∀ g a, R g a → φ g = q a := by
  choose c hc using hex
  exact ⟨MonoidHom.mk' (fun g => q (c g)) fun g h => by
    rw [hwd _ _ _ (hc _) (hmul _ _ _ _ (hc g) (hc h)), map_mul], fun g a h => hwd _ _ _ (hc g) h⟩

/-- An abstract group of ideles. -/
structure Idl (F K J : Type) [Field F] [Field K] [Algebra F K] [CommGroup J] where
  ev : ∀ v : Pl F K, J →* v.Completionˣ
  fin : ∀ x, {v | (cp v).ord (ev v x) ≠ 0}.Finite
  mk' : ∀ f : ∀ v : Pl F K, v.Completionˣ, {v | (cp v).ord (f v) ≠ 0}.Finite →
    ∃ x, ∀ v, ev v x = f v

namespace Idl

variable {J : Type} [CommGroup J] (I : Idl F K J)

def IsPr (x : J) : Prop := ∃ a : Kˣ, ∀ v, I.ev v x = toC v a

variable (L) in
def IsNm (x : J) : Prop := ∀ v, I.ev v x ∈ lnrm L v

variable (L) in
def grp : Subgroup J := Subgroup.closure ({x | I.IsPr x} ∪ {x | I.IsNm L x})

/-- The divisor of an idele. -/
def dv (x : J) : Dv F K := Finsupp.ofSupportFinite (fun v => (cp v).ord (I.ev v x)) (I.fin x)

theorem dv_apply (x : J) (v : Pl F K) : I.dv x v = (cp v).ord (I.ev v x) := rfl

theorem exists_single (v : Pl F K) (y : v.Completionˣ) :
    ∃ x, I.ev v x = y ∧ ∀ w, w ≠ v → I.ev w x = 1 := by
  classical
  let f : ∀ w : Pl F K, w.Completionˣ := Pi.mulSingle v y
  have hf : ∀ w, w ≠ v → f w = 1 := fun w hw => Pi.mulSingle_eq_of_ne hw _
  obtain ⟨x, hx⟩ := I.mk' f ((Set.finite_singleton v).subset fun w hw => by
    by_contra hne
    apply hw
    show (cp w).ord (f w) = 0
    rw [hf w hne, Units.val_one, TauCeti.Place.ord_one])
  exact ⟨x, by rw [hx]; exact Pi.mulSingle_eq_same (M := fun w : Pl F K => w.Completionˣ) v y, fun w hw => by rw [hx, hf w hw]⟩

theorem exists_pr [FF F K] (a : Kˣ) : ∃ x, ∀ v, I.ev v x = toC v a :=
  I.mk' (fun v => toC v a) ((pdiv F a).support.finite_toSet.subset fun v hv => by
    simpa [ord_C] using hv)

end Idl

variable [FF F K] [FF F L] [Finite F] [IsGalois K L] [IsCyclic Gal(L/K)]

/-- Hasse's norm theorem. -/
theorem hasse (a : Kˣ) (h : ∀ v : Pl F K, toC v a ∈ lnrm L v) : a ∈ (nrm K L).range := by
  refine hasse_approx (F := F) a fun v d => ?_
  obtain ⟨y, hy⟩ := exists_nrm_near (h v) d
  exact ⟨y, toC_mem_cC.1 (by rwa [map_div])⟩

/-- Data for a cyclic extension, with control of local norms. -/
structure Good (F K L : Type) [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] [FiniteDimensional K L] [FF F K] [FF F L]
    [Algebra.IsSeparable K L] where
  S₀ : Finset (Pl F K)
  d : ℕ
  C : CycData F K L S₀ d
  opn : ∀ v ∈ S₀, cC v d ≤ lnrm L v
  good : ∀ v ∉ S₀, cC v 1 ≤ lnrm L v

theorem nonempty_good : Nonempty (Good F K L) := by
  classical
  choose e he using exists_cC_le_lnrm (F := F) (K := K) L
  set S₀ := (finite_not_cC_le (F := F) K L).toFinset
  obtain ⟨C⟩ := exists_cycData (F := F) (K := K) (L := L) S₀ (S₀.sup e)
  exact ⟨⟨S₀, _, C, fun v hv => (cong_anti subset_rfl (Finset.le_sup hv)).trans (he v),
    fun v hv => not_not.1 fun h => hv ((Set.Finite.mem_toFinset _).2 h)⟩⟩

namespace Good

variable (G : Good F K L)

theorem cC_le {v : Pl F K} : cC v G.d ≤ lnrm L v := by
  by_cases h0 : v ∈ G.S₀
  · exact G.opn v h0
  · exact fun x hx => G.good v h0 (mem_cC.2 ((mem_cC.1 hx).mono
      (by exact_mod_cast le_max_right G.d 1)))

theorem N_le {v : Pl F K} (hv : v ∈ G.C.S) : G.C.N ≤ (lnrm L v).comap (toC v) :=
  G.C.le.trans (sup_le (by rintro _ ⟨y, rfl⟩; exact nrm_mem_lnrm v y)
    fun a ha => G.cC_le (toC_mem_cC.2 (cong_single ha hv)))

theorem out_iff {v : Pl F K} (hv : v ∉ G.C.S) (x : v.Completionˣ) :
    x ∈ lnrm L v ↔ (fv L v : ℤ) ∣ (cp v).ord x :=
  mem_lnrm_iff (fun h => hv (G.C.ram_sub h)) (G.good v fun h => hv (G.C.sub h)) x

/-- The group of norm classes. -/
def H : Subgroup Kˣ := G.C.N ⊔ (outT F G.C.S).ker

/-- The quotient. -/
def Q : Type := Kˣ ⧸ G.H

instance : CommGroup G.Q := QuotientGroup.Quotient.commGroup G.H

def q : Kˣ →* G.Q := QuotientGroup.mk' G.H

theorem q_surj : Function.Surjective G.q := QuotientGroup.mk_surjective

theorem card_Q : Nat.card G.Q = Module.finrank K L := G.C.index

theorem finite_Q : Finite G.Q :=
  Nat.finite_of_card_ne_zero (by rw [G.card_Q]; exact Module.finrank_pos.ne')

theorem q_eq_one {a : Kˣ} : G.q a = 1 ↔ a ∈ G.H := QuotientGroup.eq_one_iff a

theorem q_eq {a b : Kˣ} : G.q a = G.q b ↔ a / b ∈ G.H := QuotientGroup.eq_iff_div_mem

theorem q_cong {a : Kˣ} (h : a ∈ cong G.C.S G.C.e) : G.q a = 1 :=
  G.q_eq_one.2 (Subgroup.mem_sup_left (G.C.cong_le h))

theorem q_nrm (y : Lˣ) : G.q (nrm K L y) = 1 :=
  G.q_eq_one.2 (Subgroup.mem_sup_left (G.C.nrm_le ⟨y, rfl⟩))

theorem q_out {a : Kˣ} (h : ∀ v ∉ G.C.S, v.ord a = 0) : G.q a = 1 :=
  G.q_eq_one.2 (Subgroup.mem_sup_right (mem_ker_outT.2 h))

theorem q_eq_of_out {a b : Kˣ} (h : ∀ v ∉ G.C.S, v.ord a = v.ord b) : G.q a = G.q b := by
  rw [← div_eq_one, ← map_div]
  exact G.q_out fun v hv => by rw [ord_divU, h v hv, sub_self]

theorem exists_lift (D : Dv F K) : ∃ a : Kˣ, ∀ v ∉ G.C.S, v.ord a = D v := by
  obtain ⟨a, ha⟩ := G.C.surj (Multiplicative.ofAdd (drop G.C.S D))
  exact ⟨a, fun v hv => by simpa using drop_eq_iff.1 (congrArg Multiplicative.toAdd ha) v hv⟩

/-- The class of a divisor outside `S`. -/
theorem exists_dcls : ∃ φ : away G.C.S →+ Additive G.Q,
    ∀ (D : Dv F K) (a : Kˣ), (∀ v ∉ G.C.S, v.ord a = D v) → ext φ D = G.q a := by
  obtain ⟨φ, hφ⟩ := exists_hom_of_rel (G := Multiplicative (away G.C.S))
    (fun D (b : Kˣ) => ∀ v ∉ G.C.S, v.ord b = ((Multiplicative.toAdd D : away G.C.S) : Dv F K) v) G.q
    (fun D => G.exists_lift _)
    (fun D E b c hb hc v hv => by rw [ord_mulU, hb v hv, hc v hv]; rfl)
    (fun D b c hb hc => G.q_eq_of_out fun v hv => by rw [hb v hv, hc v hv])
  refine ⟨MonoidHom.toAdditiveRight φ, fun D a h => hφ _ a fun v hv => ?_⟩
  rw [h v hv, toAdd_ofAdd, drop_of_notMem hv]

theorem dcls_pdiv {φ : away G.C.S →+ Additive G.Q}
    (hφ : ∀ (D : Dv F K) (a : Kˣ), (∀ v ∉ G.C.S, v.ord a = D v) → ext φ D = G.q a) (a : Kˣ) :
    ext φ (pdiv F a) = G.q a := hφ _ a fun v _ => by simp

/-- Divisors whose orders are multiples of the residue degrees die. -/
theorem q_out_dvd {a : Kˣ} (h : ∀ v ∉ G.C.S, (fv L v : ℤ) ∣ v.ord a) : G.q a = 1 := by
  classical
  let E : Dv F L := Finsupp.onFinset ((pdiv F a).support.image (abv L))
    (fun w => if abv L (dn K w) = w then (dn K w).ord a / ine K w else 0) fun w hw => by
      split_ifs at hw with h
      · refine Finset.mem_image.2 ⟨dn K w, ?_, h⟩
        rw [Finsupp.mem_support_iff, pdiv_apply]
        intro h0; simp [h0] at hw
      · exact absurd rfl hw
  obtain ⟨y, hy⟩ := G.C.surjL (Multiplicative.ofAdd (drop (up L G.C.S) E))
  have hy' := drop_eq_iff.1 (congrArg Multiplicative.toAdd hy)
  rw [← G.q_nrm y]
  refine G.q_eq_of_out fun v hv => ?_
  rw [← pdiv_apply (nrm K L y), ← dnorm_pdiv]
  have : dnorm K L (pdiv F y) v = dnorm K L E v := by
    rw [dnorm_apply, dnorm_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hy' w (by rwa [mem_up, mem_fib.1 hw])]
  rw [this, dnorm_apply, Finset.sum_eq_single_of_mem (abv L v) (mem_fib.2 (dn_abv v))]
  · simp only [E, Finsupp.onFinset_apply, dn_abv, if_true]
    exact (Int.mul_ediv_cancel' (h v hv)).symm
  · intro w hw hne
    simp [E, mem_fib.1 hw, Ne.symm hne]

theorem dcls_eq_one {φ : away G.C.S →+ Additive G.Q}
    (hφ : ∀ (D : Dv F K) (a : Kˣ), (∀ v ∉ G.C.S, v.ord a = D v) → ext φ D = G.q a)
    (D : Dv F K) (hD : ∀ v ∉ G.C.S, (fv L v : ℤ) ∣ D v) : ext φ D = 1 := by
  obtain ⟨a, ha⟩ := G.exists_lift D
  rw [hφ D a ha]
  exact G.q_out_dvd fun v hv => by rw [ha v hv]; exact hD v hv

section Ideles
variable {J : Type} [CommGroup J] (I : Idl F K J)

/-- `a` approximates the idele `x` at the places of `S`. -/
def Near (x : J) (a : Kˣ) : Prop := ∀ v ∈ G.C.S, I.ev v x / toC v a ∈ cC v (max G.C.e G.d)

theorem exists_near' (x : J) : ∃ a, G.Near I x a := by
  choose b hb using fun v => exists_near_mul v (I.ev v x) (max G.C.e G.d)
  obtain ⟨a, ha⟩ := exists_approx G.C.S (max G.C.e G.d) b
  refine ⟨a, fun v hv => ?_⟩
  have := div_mem (hb v) (toC_mem_cC.2 (ha v hv))
  rwa [map_div, div_div_div_cancel_right] at this

/-- The class map on ideles. -/
theorem exists_cls : ∃ Φ : J →* G.Q, Function.Surjective Φ ∧ Φ.ker = I.grp L ∧
    ∀ (x : J) (a : Kˣ), (∀ v ∈ G.C.S, I.ev v x = 1) →
      (∀ v ∉ G.C.S, v.ord a = (cp v).ord (I.ev v x)) → Φ x = (G.q a)⁻¹ := by
  obtain ⟨α, hα⟩ := exists_hom_of_rel (G.Near I) G.q (G.exists_near' I)
    (fun x y a b hx hy v hv => by
      rw [map_mul, map_mul, mul_div_mul_comm]; exact mul_mem (hx v hv) (hy v hv))
    (fun x a b ha hb => by
      rw [← div_eq_one, ← map_div]
      refine G.q_cong (cong_of_forall fun v hv => toC_mem_cC.1 ?_)
      have := div_mem (hb v hv) (ha v hv)
      rw [div_div_div_cancel_left] at this
      rw [map_div]; exact cong_anti subset_rfl (le_max_left _ _) this)
  obtain ⟨β, hβ⟩ := exists_hom_of_rel (G := J)
    (fun x (b : Kˣ) => ∀ v ∉ G.C.S, v.ord b = (cp v).ord (I.ev v x)) G.q
    (fun x => G.exists_lift (I.dv x))
    (fun x y a b hx hy v hv => by rw [ord_mulU, map_mul, ord_mulU, hx v hv, hy v hv])
    (fun x a b ha hb => G.q_eq_of_out fun v hv => by rw [ha v hv, hb v hv])
  have hpr : ∀ (x : J) (c : Kˣ), (∀ v, I.ev v x = toC v c) → α x = G.q c ∧ β x = G.q c :=
    fun x c h => ⟨hα x c fun v _ => by rw [h, div_self']; exact one_mem _,
      hβ x c fun v _ => by rw [h, ord_toC]⟩
  refine ⟨α / β, fun g => ?_, le_antisymm (fun x hx => ?_) ?_, fun x a h1 h2 => ?_⟩
  · obtain ⟨a, rfl⟩ := G.q_surj g
    obtain ⟨x, hx⟩ := I.mk' (fun v => open Classical in if v ∈ G.C.S then toC v a else 1)
      (G.C.S.finite_toSet.subset fun v hv => by
        by_contra h
        have h' : v ∉ G.C.S := h
        simp [h'] at hv)
    refine ⟨x, ?_⟩
    rw [MonoidHom.div_apply, hα x a fun v hv => by rw [hx, if_pos hv, div_self']; exact one_mem _,
      hβ x 1 fun v hv => by rw [hx, if_neg hv]; simp, map_one, div_one]
  · obtain ⟨a, ha⟩ := G.exists_near' I x
    obtain ⟨b, hb⟩ := G.exists_lift (I.dv x)
    rw [MonoidHom.mem_ker, MonoidHom.div_apply, hα x a ha, hβ x b hb, div_eq_one, G.q_eq] at hx
    obtain ⟨n, hn, u, hu, e⟩ := Subgroup.mem_sup.1 hx
    obtain ⟨y, hy⟩ := I.exists_pr (a / n)
    have hnm : I.IsNm L (x / y) := fun v => by
      rw [map_div, hy, map_div]
      by_cases hv : v ∈ G.C.S
      · have h1 : I.ev v x / toC v a ∈ lnrm L v :=
          G.cC_le (cong_anti subset_rfl (le_max_right _ _) (ha v hv))
        have h2 : toC v n ∈ lnrm L v := G.N_le hv hn
        rw [div_div_eq_mul_div, mul_div_right_comm]
        exact mul_mem h1 h2
      · have : a / n = b * u := by
          rw [div_eq_iff_eq_mul, mul_comm, mul_comm b, ← mul_assoc, e, div_mul_cancel]
        rw [G.out_iff hv, ← map_div, this, ord_divU, ord_toC, ord_mulU,
          mem_ker_outT.1 hu v hv, hb v hv, I.dv_apply]
        simp
    rw [← mul_div_cancel y x]
    exact mul_mem (Subgroup.subset_closure (Or.inl ⟨_, hy⟩)) (Subgroup.subset_closure (Or.inr hnm))
  · rw [Idl.grp, Subgroup.closure_le]
    rintro x (⟨c, hc⟩ | hx)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.div_apply, (hpr x c hc).1,
        (hpr x c hc).2, div_self']
    · obtain ⟨a, ha⟩ := G.exists_near' I x
      obtain ⟨b, hb⟩ := G.exists_lift (I.dv x)
      rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.div_apply, hα x a ha, hβ x b hb,
        G.q_out_dvd (a := b) fun v hv => by rw [hb v hv]; exact fv_dvd_lnrm (hx v), div_one,
        G.q_eq_one]
      refine Subgroup.mem_sup_left (G.C.mem_of_approx a fun v hv => ?_)
      obtain ⟨y, hy⟩ := exists_nrm_near (hx v) G.C.e
      refine ⟨y, toC_mem_cC.1 ?_⟩
      have := div_mem hy (cong_anti subset_rfl (le_max_left _ _) (ha v hv))
      rwa [div_div_div_cancel_left, ← map_div] at this
  · rw [MonoidHom.div_apply, hα x 1 fun v hv => by rw [h1 v hv, map_one, div_one]; exact one_mem _,
      hβ x a h2, map_one, one_div]

include G in
theorem index_grp : (I.grp L).index = Module.finrank K L := by
  obtain ⟨Φ, hs, hk, -⟩ := G.exists_cls I
  rw [← hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top, G.card_Q]

end Ideles

end Good

end

end ClassField
