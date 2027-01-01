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

public import FunctionFieldKernel.Squares.Selmer

/-!
# The homomorphism `Det` on ideals
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
open scoped Classical

set_option autoImplicit false
set_option linter.all false

namespace SquareClasses

open KernelCore

open IsDedekindDomain Ideal

variable {K : Type} [Field K] [FFld K] [RatF K] {T Q : Finset (Pl K)}

theorem zmod2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

/-- The quadratic character at `v`. -/
noncomputable def chi (v : Pl K) (x : K) : ZMod 2 := if SqAt v x then 0 else 1

theorem chi_eq_zero {v : Pl K} {x : K} : chi v x = 0 ↔ SqAt v x := by simp [chi]

theorem chi_mul {v : Pl K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (ex : Even (ord v x))
    (ey : Even (ord v y)) : chi v (x * y) = chi v x + chi v y := by
  simp only [chi, sqAt_mul_iff_iff v hx hy ex ey]
  by_cases h1 : SqAt v x <;> by_cases h2 : SqAt v y <;> simp [h1, h2]; decide

/-- The vector of characters at the places of `Q`. -/
noncomputable def det (Q : Finset (Pl K)) (x : K) : Q → ZMod 2 := fun v => chi v.1 x

/-- `x` is nonzero with even valuation on `Q`. -/
def EvOn (Q : Finset (Pl K)) (x : K) : Prop := x ≠ 0 ∧ ∀ v ∈ Q, Even (ord v x)

theorem EvOn.mul {x y : K} (hx : EvOn Q x) (hy : EvOn Q y) : EvOn Q (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, fun v hv => by
    rw [ord_mul v hx.1 hy.1]; exact (hx.2 v hv).add (hy.2 v hv)⟩

theorem det_mul {x y : K} (hx : EvOn Q x) (hy : EvOn Q y) : det Q (x * y) = det Q x + det Q y :=
  funext fun v => chi_mul hx.1 hy.1 (hx.2 v v.2) (hy.2 v v.2)

theorem det_eq_zero {x : K} : det Q x = 0 ↔ ∀ v ∈ Q, SqAt v x :=
  ⟨fun h v hv => chi_eq_zero.1 (congrFun h ⟨v, hv⟩), fun h => funext fun v => chi_eq_zero.2 (h v v.2)⟩

theorem det_of_isSquare {x : K} (hx : x ≠ 0) (h : IsSquare x) : det Q x = 0 :=
  det_eq_zero.2 fun v _ => sqAt_of_isSquare v hx h

theorem vec_add_self (x : Q → ZMod 2) : x + x = 0 := funext fun _ => zmod2_add_self _

theorem vec_eq_iff {x y : Q → ZMod 2} : x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, neg_eq_of_add_eq_zero_left (vec_add_self y)]

theorem det_congr {x y : K} (hx : EvOn Q x) (hy : EvOn Q y) (h : IsSquare (x * y)) :
    det Q x = det Q y := by
  rw [← vec_eq_iff, ← det_mul hx hy]; exact det_of_isSquare (mul_ne_zero hx.1 hy.1) h

/-- The setting for `Det`. -/
structure Setting (T Q : Finset (Pl K)) : Prop where
  gen : GenCl T
  odd : ∀ q ∉ T, (2 : OInt K) ∉ q.asIdeal
  disj : ∀ v ∈ Q, v ∉ T

theorem inB_evOn (hQ : ∀ v ∈ Q, v ∉ T) {b : K} (hb : InB T b) : EvOn Q b :=
  ⟨hb.1, fun v hv => hb.2 v (hQ v hv)⟩

/-- `D₀ = det B₀`. -/
noncomputable def D0 (T Q : Finset (Pl K)) : AddSubgroup (Q → ZMod 2) :=
  AddSubgroup.closure {x | ∃ b, InB T b ∧ det Q b = x}

/-- The target of `Det`. -/
abbrev Grp (T Q : Finset (Pl K)) := (Q → ZMod 2) ⧸ D0 T Q

noncomputable scoped instance : Fintype (Grp T Q) := Fintype.ofFinite _

theorem grp_add_self (x : Grp T Q) : x + x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H x => rw [← QuotientAddGroup.mk_add, vec_add_self]; rfl

variable (T Q) in
/-- The class of `det x` modulo `D₀`. -/
noncomputable def cls (x : K) : Grp T Q := QuotientAddGroup.mk (det Q x)

theorem cls_mul {x y : K} (hx : EvOn Q x) (hy : EvOn Q y) : cls T Q (x * y) = cls T Q x + cls T Q y := by
  rw [cls, det_mul hx hy]; rfl

theorem cls_of_inB {b : K} (hb : InB T b) : cls T Q b = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨b, hb, rfl⟩)

theorem cls_congr {x y : K} (hx : EvOn Q x) (hy : EvOn Q y) (h : SamePar T x y) :
    cls T Q x = cls T Q y := by
  have : cls T Q (x * y) = 0 := cls_of_inB ⟨mul_ne_zero hx.1 hy.1, fun q hq => by
    obtain ⟨i, hi⟩ := h q hq
    rw [ord_mul q hx.1 hy.1]; exact ⟨i + ord q y, by omega⟩⟩
  rw [cls_mul hx hy, add_eq_zero_iff_eq_neg, neg_eq_of_add_eq_zero_left (grp_add_self _)] at this
  exact this

theorem cls_of_sqAt {x : K} (h : ∀ v ∈ Q, SqAt v x) : cls T Q x = 0 := by
  rw [cls, det_eq_zero.2 h]; rfl

/-- `b` represents the ideal `e` modulo squares outside `T`. -/
def Rep (T : Finset (Pl K)) (e : Ideal (OInt K)) (b : K) : Prop :=
  b ≠ 0 ∧ ∀ q ∉ T, Even (ord q b - ex q e)

theorem Rep.samePar {e : Ideal (OInt K)} {b c : K} (hb : Rep T e b) (hc : Rep T e c) :
    SamePar T b c := fun q hq => by
  obtain ⟨i, hi⟩ := hb.2 q hq; obtain ⟨j, hj⟩ := hc.2 q hq; exact ⟨i - j, by omega⟩

theorem rep_out {b : OInt K} (hb : b ≠ 0) : Rep T (out T b) (up b) :=
  ⟨coe_ne_zero' hb, fun q hq => by rw [ord_out T hq hb]; simp⟩

theorem Rep.mul {e f : Ideal (OInt K)} {b c : K} (he : e ≠ 0) (hf : f ≠ 0) (hb : Rep T e b)
    (hc : Rep T f c) : Rep T (e * f) (b * c) :=
  ⟨mul_ne_zero hb.1 hc.1, fun q hq => by
    rw [ord_mul q hb.1 hc.1, ex_mul q he hf]
    obtain ⟨i, hi⟩ := hb.2 q hq; obtain ⟨j, hj⟩ := hc.2 q hq
    exact ⟨i + j, by push_cast; omega⟩⟩

/-- `e` is a nonzero ideal prime to `T ∪ Q`. -/
def Adm' (T Q : Finset (Pl K)) (e : Ideal (OInt K)) : Prop := Prime' T e ∧ ∀ v ∈ Q, ex v e = 0

theorem Adm'.mul {e f : Ideal (OInt K)} (he : Adm' T Q e) (hf : Adm' T Q f) : Adm' T Q (e * f) :=
  ⟨he.1.mul hf.1, fun v hv => by rw [ex_mul v he.1.1 hf.1.1, he.2 v hv, hf.2 v hv]⟩

theorem adm_iff {e : Ideal (OInt K)} : Adm' T Q e ↔ Prime' (T ∪ Q) e :=
  ⟨fun h => ⟨h.1.1, fun v hv => (Finset.mem_union.1 hv).elim (h.1.2 v) (h.2 v)⟩,
    fun h => ⟨⟨h.1, fun v hv => h.2 v (Finset.mem_union_left _ hv)⟩,
      fun v hv => h.2 v (Finset.mem_union_right _ hv)⟩⟩

variable (T Q) in
/-- **`Det`** on ideals. -/
noncomputable def Det (e : Ideal (OInt K)) : Grp T Q :=
  if h : ∃ b, Rep T e b then cls T Q h.choose else 0

namespace Setting

variable (hs : Setting T Q)
include hs

theorem mem_D0 {x : Q → ZMod 2} : x ∈ D0 T Q ↔ ∃ b, InB T b ∧ det Q b = x := by
  refine ⟨fun h => ?_, fun h => AddSubgroup.subset_closure h⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨1, ⟨one_ne_zero, fun q _ => by simp⟩, det_of_isSquare one_ne_zero IsSquare.one⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, rfl⟩ := hx; obtain ⟨c, hc, rfl⟩ := hy
    exact ⟨b * c, inB_mul hb hc, det_mul (inB_evOn hs.disj hb) (inB_evOn hs.disj hc)⟩
  | neg x _ hx => rwa [neg_eq_of_add_eq_zero_left (vec_add_self x)]

theorem evOn {e : Ideal (OInt K)} {b : K} (he : Adm' T Q e) (hb : Rep T e b) : EvOn Q b :=
  ⟨hb.1, fun v hv => by simpa [he.2 v hv] using hb.2 v (hs.disj v hv)⟩

theorem exists_rep {e : Ideal (OInt K)} (he : e ≠ 0) : ∃ b, Rep T e b := by
  obtain ⟨b, hb, h⟩ := hs.gen.exists_gen' he
  exact ⟨up b, coe_ne_zero' hb, fun q hq => by rw [h q hq]; simp⟩

theorem Det_eq {e : Ideal (OInt K)} {b : K} (he : Adm' T Q e) (hb : Rep T e b) :
    Det T Q e = cls T Q b := by
  have h : ∃ b, Rep T e b := ⟨b, hb⟩
  rw [Det, dite_eq_left h]
  exact cls_congr (hs.evOn he h.choose_spec) (hs.evOn he hb) (h.choose_spec.samePar hb)

theorem Det_mul {e f : Ideal (OInt K)} (he : Adm' T Q e) (hf : Adm' T Q f) :
    Det T Q (e * f) = Det T Q e + Det T Q f := by
  obtain ⟨b, hb⟩ := hs.exists_rep he.1.1
  obtain ⟨c, hc⟩ := hs.exists_rep hf.1.1
  rw [hs.Det_eq he hb, hs.Det_eq hf hc, hs.Det_eq (he.mul hf) (hb.mul he.1.1 hf.1.1 hc),
    cls_mul (hs.evOn he hb) (hs.evOn hf hc)]

theorem Det_out {b : OInt K} (hb : b ≠ 0) (he : Adm' T Q (out T b)) : Det T Q (out T b) = cls T Q (up b) :=
  hs.Det_eq he (rep_out hb)

theorem Det_span {b : OInt K} (he : Adm' T Q (span {b})) : Det T Q (span {b}) = cls T Q (up b) := by
  have hb : b ≠ 0 := by rintro rfl; exact he.1.1 (by simp)
  exact hs.Det_eq he ⟨coe_ne_zero' hb, fun q _ => by rw [ord_eq_ex q hb]; simp⟩

theorem Det_eq_zero {e : Ideal (OInt K)} {b : K} (he : Adm' T Q e) (hb : Rep T e b) :
    Det T Q e = 0 ↔ ∃ c, InB T c ∧ ∀ v ∈ Q, SqAt v (b * c) := by
  rw [hs.Det_eq he hb, cls, QuotientAddGroup.eq_zero_iff, hs.mem_D0]
  refine exists_congr fun c => and_congr_right fun hc => ?_
  rw [← det_eq_zero, det_mul (hs.evOn he hb) (inB_evOn hs.disj hc), vec_eq_iff, eq_comm]

theorem adm_out {b : OInt K} (hb : b ≠ 0) (h : ∀ v ∈ Q, b ∉ v.asIdeal) : Adm' T Q (out T b) :=
  ⟨prime_outI T _, fun v hv => by
    have := ord_out T (hs.disj v hv) hb
    rw [(ord_coe_eq_zero v hb).2 (h v hv)] at this; exact_mod_cast this⟩

/-! ### The character on elements -/

theorem evOn_of_prime {a : OInt K} (ha : ∀ v ∈ Q, a ∉ v.asIdeal) (h0 : a ≠ 0) : EvOn Q (up a) :=
  ⟨coe_ne_zero' h0, fun v hv => by rw [(ord_coe_eq_zero v h0).2 (ha v hv)]; simp⟩

theorem cls_congr_mod {a b : OInt K} (ha : ∀ v ∈ Q, a ∉ v.asIdeal) (h : ∀ v ∈ Q, a - b ∈ v.asIdeal) :
    cls T Q (up a) = cls T Q (up b) := by
  unfold cls; congr 1; funext v
  have ha' := ha v v.2
  have hb' : b ∉ v.1.asIdeal := fun hb => ha' (by simpa using add_mem (h v v.2) hb)
  have e : red v.1 a = red v.1 b := (red_eq_iff _).2 (h v v.2)
  simp only [det, chi, sqAt_coe_iff _ ha', sqAt_coe_iff _ hb', resSq_iff, e]

theorem exists_det_eq (x : Q → ZMod 2) : ∃ a : OInt K, (∀ v ∈ Q, a ∉ v.asIdeal) ∧ det Q (up a) = x := by
  have key : ∀ v : Q, ∃ a : OInt K, a ∉ v.1.asIdeal ∧ chi v.1 (up a) = x v := by
    intro v
    rcases zmod2 (x v) with h | h
    · exact ⟨1, (Ideal.ne_top_iff_one _).1 v.1.isPrime.ne_top,
        by rw [h, chi_eq_zero, up, map_one]; exact sqAt_of_isSquare _ one_ne_zero IsSquare.one⟩
    · have h2 : ringChar (RF v.1) ≠ 2 := fun e => hs.odd v (hs.disj v v.2) ((red_eq_zero _).1 (by
        have := ringChar.Nat.cast_ringChar (R := RF v.1)
        rw [e] at this; rw [map_ofNat]; exact_mod_cast this))
      obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare h2
      obtain ⟨a, rfl⟩ := red_surj v.1 r
      have ha : a ∉ v.1.asIdeal := fun hm => hr (by rw [(red_eq_zero _).2 hm]; exact IsSquare.zero)
      exact ⟨a, ha, by rw [h, chi, ite_eq_right (by rwa [sqAt_coe_iff _ ha, resSq_iff])]⟩
  choose f hf hfx using key
  obtain ⟨a, ha⟩ := exists_forall_sub_mem_ideal (s := Q) (·.asIdeal) (fun _ => 1)
    (fun v _ => v.prime) (fun _ _ _ _ h h' => h (HeightOneSpectrum.ext h')) f
  have ha' : ∀ v : Q, a - f v ∈ v.1.asIdeal := fun v => by simpa using ha v v.2
  have hn : ∀ v : Q, a ∉ v.1.asIdeal := fun v hm => hf v (by simpa using sub_mem hm (ha' v))
  refine ⟨a, fun v hv => hn ⟨v, hv⟩, funext fun v => ?_⟩
  rw [← hfx v]
  have e : red v.1 a = red v.1 (f v) := (red_eq_iff _).2 (ha' v)
  simp only [det, chi, sqAt_coe_iff _ (hn v), sqAt_coe_iff _ (hf v), resSq_iff, e]

theorem cls_surj (ξ : Grp T Q) : ∃ a : OInt K, (∀ v ∈ Q, a ∉ v.asIdeal) ∧ cls T Q (up a) = ξ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  obtain ⟨a, ha, rfl⟩ := hs.exists_det_eq x
  exact ⟨a, ha, rfl⟩

/-- `2 ^ #Q ≤ |B₀| * |G|`. -/
theorem card_grp {R : Finset (OInt K)} (hR : ∀ r ∈ R, InB T (up r))
    (hcov : ∀ b, InB T b → ∃ r ∈ R, IsSquare (b * up r)) :
    2 ^ Q.card ≤ R.card * Fintype.card (Grp T Q) := by
  have h1 : Nat.card (D0 T Q) ≤ R.card := by
    rw [← Nat.card_eq_finsetCard]
    have : ∀ x : D0 T Q, ∃ r : R, det Q (up r.1) = x := fun x => by
      obtain ⟨b, hb, e⟩ := hs.mem_D0.1 x.2
      obtain ⟨r, hr, h⟩ := hcov b hb
      exact ⟨⟨r, hr⟩, (det_congr (inB_evOn hs.disj hb) (inB_evOn hs.disj (hR r hr)) h).symm.trans e⟩
    choose f hf using this
    exact Nat.card_le_card_of_injective f fun x y e => Subtype.ext (by rw [← hf, ← hf, e])
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (D0 T Q)
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_finsetCard] at h2
  rw [h2, ← Nat.card_eq_fintype_card, mul_comm R.card]
  exact Nat.mul_le_mul_left _ h1

/-! ### Cleanness -/

omit hs in
/-- Cleanness in terms of ideals. -/
def CleanI (T Q : Finset (Pl K)) (z h : OInt K) : Prop :=
  ∀ e, e ∣ out T z * out T h → Det T Q e = 0 →
    e = 1 ∨ e = out T z ∨ e = out T h ∨ e = out T z * out T h

omit hs in
theorem samePar_of_rep {e : Ideal (OInt K)} {b : K} {c : OInt K} (hc : c ≠ 0) (hb : Rep T e b)
    (he : e = out T c) : SamePar T b (up c) := hb.samePar (he ▸ rep_out hc)

theorem cleanEl {z h : OInt K} (hz : z ≠ 0) (hh : h ≠ 0) (hF : Adm' T Q (out T (z * h)))
    (hc : CleanI T Q z h) : CleanEl T Q (up z) (up h) := by
  intro b hb hpar hQ
  rw [out_mul T hz hh] at hF
  set e := pp ((fac (out T z * out T h)).filter fun q => Odd (ord q b)) fun _ => 1
  have he0 : e ≠ 0 := pp_ne _ _
  have hex : ∀ q, ex q e = if q ∉ T ∧ Odd (ord q b) then 1 else 0 := fun q => by
    simp only [e, ex_pp, Finset.mem_filter]
    congr 1
    refine propext ⟨fun ⟨h1, h2⟩ => ⟨fun hT => ?_, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
    · exact (ex_pos_of_mem hF.1.1 h1).ne' (hF.1.2 q hT)
    · by_contra hn
      have := (hpar q h1 h2)
      rw [show up z * up h = up (z * h) by simp, ← ord_out T h1 (mul_ne_zero hz hh),
        out_mul T hz hh, (ex_eq_zero_of_notMem hF.1.1 hn)] at this
      simp at this
  have hdvd : e ∣ out T z * out T h := by
    rw [dvd_iff_ex he0 hF.1.1]
    intro q
    simp only [e, ex_pp, Finset.mem_filter]
    split_ifs with h'
    · exact ex_pos_of_mem hF.1.1 h'.1
    · exact Nat.zero_le _
  have hadm : Adm' T Q e := adm_iff.2 ((adm_iff.1 hF).of_dvd hdvd)
  have hrep : Rep T e b := ⟨hb, fun q hq => by
    rw [hex]
    simp only [hq, not_false_eq_true, true_and]
    split_ifs with ho
    · obtain ⟨i, hi⟩ := ho; exact ⟨i, by push_cast; omega⟩
    · simpa using Int.not_odd_iff_even.1 ho⟩
  have hdet : Det T Q e = 0 := by rw [hs.Det_eq hadm hrep]; exact cls_of_sqAt hQ
  rcases hc e hdvd hdet with h' | h' | h' | h'
  · exact Or.inl fun q hq => by simpa [h', ex_one] using hrep.2 q hq
  · exact Or.inr (Or.inl (samePar_of_rep hz hrep h'))
  · exact Or.inr (Or.inr (Or.inl (samePar_of_rep hh hrep h')))
  · have := samePar_of_rep (mul_ne_zero hz hh) hrep (h'.trans (out_mul T hz hh).symm)
    rw [show up (z * h) = up z * up h by simp] at this
    exact Or.inr (Or.inr (Or.inr this))

end Setting

end SquareClasses
