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

public import ThinPart.GapTheory.QDivA

@[expose] public section

set_option linter.all false

/-!
# Division algebras: local families of cosets and their global realization
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField Module Finset GapTheory.QF
open GapTheory.QF.Algebra (Q toM ofM splitEquiv qinv mul_qinv qinv_mul nrd_qinv Bd
  bd_iff nadd_le_of nsub_le_of nmul_le mle1 emb Splits norm_eq_of_sub_lt exists_sqrt
  norm_eq_one_of_sq norm_le_one_of_sq pi)
open GapTheory.QF.Approx (Ctx bd_mul bd_mul1 bd_star bd_one nv nv_pos exists_common
  exists_pow_pi_le pow_pi_anti outOf mem_outOf Itg itg_of_isIntegral)
open GapTheory.QF.Approx.Ctx (At InO exists_conj_bd finite_not_at toLoc_mem_K_zero)
open scoped Classical

noncomputable section

section Loc

variable {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {a b : F}

/-- Integral witnesses of splitting at a good place. -/
theorem exists_int_split (h2 : ‖(2 : F)‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : Splits a b) :
    ∃ s t : F, ‖s‖ ≤ 1 ∧ ‖t‖ ≤ 1 ∧ s ^ 2 - a * t ^ 2 = b := by
  obtain ⟨s, t, h⟩ := h
  by_cases ht : ‖t‖ ≤ 1
  · refine ⟨s, t, norm_le_one_of_sq ?_, ht, h⟩
    rw [show s ^ 2 = b + a * t ^ 2 by rw [← h]; ring]
    refine nadd_le_of hb.le ?_
    rw [norm_mul, ha, one_mul, norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht
  push Not at ht
  have t0 : t ≠ 0 := norm_pos_iff.1 (one_pos.trans ht)
  have hd : ‖(s / t) ^ 2 - a‖ < 1 := by
    rw [show (s / t) ^ 2 - a = b / t ^ 2 by rw [← h]; field_simp, norm_div, hb, norm_pow,
      div_lt_one (by positivity)]
    exact one_lt_pow₀ ht two_ne_zero
  have h1 : ‖s / t‖ = 1 := norm_eq_one_of_sq ((norm_eq_of_sub_lt (ha ▸ hd)).trans ha)
  obtain ⟨c, hc⟩ := exists_sqrt (c := a) (x₀ := s / t) (by
    rwa [norm_mul, h2, h1, one_mul, one_pow])
  have c1 : ‖c‖ = 1 := norm_eq_one_of_sq (hc ▸ ha)
  have c0 : c ≠ 0 := norm_pos_iff.1 (by rw [c1]; exact one_pos)
  subst hc
  refine ⟨(b + 1) / 2, (b - 1) / 2 / c, ?_, ?_, by field_simp; ring⟩
  · rw [norm_div, h2, div_one]; exact nadd_le_of hb.le (by simp)
  · rw [norm_div, norm_div, h2, c1, div_one, div_one]; exact nsub_le_of hb.le (by simp)

theorem m1' {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mle1 hx hy

theorem d1' {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) : ‖x / y‖ ≤ 1 := by
  rwa [norm_div, hy, div_one]

theorem ng1' {x : F} (hx : ‖x‖ ≤ 1) : ‖-x‖ ≤ 1 := by rwa [norm_neg]

variable {s t : F}

theorem bd_ofM (h2 : ‖(2 : F)‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hs : ‖s‖ ≤ 1)
    (ht : ‖t‖ ≤ 1) {p q r u : F} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    Bd 1 (ofM s t !![p, q; r, u] : Q F a b) := by
  have hq' := d1' hq ha
  have e1 := d1' (nsub_le_of hp hu) h2
  have e2 := d1' (nsub_le_of hq' hr) h2
  exact bd_iff.2 ⟨d1' (nadd_le_of hp hu) h2, d1' (nadd_le_of hq' hr) h2,
    d1' (nadd_le_of (m1' hs e1) (m1' (m1' ha.le ht) e2)) hb,
    d1' (nsub_le_of (m1' (ng1' ht) e1) (m1' hs e2)) hb⟩

theorem toM_le (ha : ‖a‖ = 1) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) {x : Q F a b} (hx : Bd 1 x) :
    ‖toM s t x 0 1‖ ≤ 1 := by
  obtain ⟨-, x1, x2, x3⟩ := bd_iff.1 hx
  exact nsub_le_of (nsub_le_of (m1' ha.le x1) (m1' (m1' ha.le ht) x2)) (m1' (m1' ha.le hs) x3)

/-- A local family of elements of norm `ν` in distinct left cosets. -/
structure LFam (ν : F) (τ : F → Q F a b) : Prop where
  bd : ∀ r, ‖r‖ ≤ 1 → Bd 1 (τ r)
  nrd_eq : ∀ r, nrd (τ r) = ν
  sep : ∀ r r', ‖r‖ ≤ 1 → ‖r'‖ ≤ 1 → Bd 1 (τ r' * qinv (τ r)) → ‖r' - r‖ ≤ ‖ν‖

theorem lfam_const {ν : F} (hν : ‖ν‖ = 1) {x : Q F a b} (hx : Bd 1 x) (hn : nrd x = ν) :
    LFam ν fun _ => x :=
  ⟨fun _ _ => hx, fun _ => hn, fun _ _ h h' _ => hν ▸ nsub_le_of h' h⟩

theorem exists_lfam (h2 : ‖(2 : F)‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : Splits a b)
    {ν : F} (hν : ‖ν‖ ≤ 1) (hν0 : ν ≠ 0) : ∃ τ : F → Q F a b, LFam ν τ := by
  obtain ⟨s, t, hs, ht, h⟩ := exists_int_split h2 ha hb h
  have ha0 : a ≠ 0 := norm_pos_iff.1 (by rw [ha]; exact one_pos)
  have hb0 : b ≠ 0 := norm_pos_iff.1 (by rw [hb]; exact one_pos)
  let E := splitEquiv ha0 hb0 s t h
  let τ : F → Q F a b := fun r => E.symm !![1, r; 0, ν]
  have hn : ∀ r, nrd (τ r) = ν := fun r => by
    rw [← QF.Algebra.equiv_det E]; simp [τ, Matrix.det_fin_two_of]
  refine ⟨τ, fun r hr => bd_ofM h2 ha hb hs ht (by simp) hr (by simp) hν, hn,
    fun r r' _ _ hg => ?_⟩
  have hn0 : nrd (τ r) ≠ 0 := (hn r).symm ▸ hν0
  have e : τ r' * qinv (τ r) = E.symm !![1, (r' - r) / ν; 0, 1] := by
    have : τ r' = E.symm !![1, (r' - r) / ν; 0, 1] * τ r := by
      simp only [τ]; rw [← map_mul]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; ring
    rw [this, mul_assoc, mul_qinv hn0, mul_one]
  rw [e] at hg
  have := toM_le ha hs ht hg
  change ‖E (E.symm _) 0 1‖ ≤ 1 at this
  rw [AlgEquiv.apply_symm_apply] at this
  simpa [norm_div, div_le_one (norm_pos_iff.2 hν0)] using this

/-- Congruent elements have integral quotient. -/
theorem bd_mul_qinv (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {x y : Q F a b} (hy : Bd 1 y)
    (h0 : nrd y ≠ 0) (h : Bd ‖nrd y‖ (x - y)) : Bd 1 (x * qinv y) := by
  have e : x * qinv y = 1 + (nrd y)⁻¹ • ((x - y) * star y) := by
    rw [← mul_smul_comm, ← qinv, sub_mul, mul_qinv h0, add_sub_cancel]
  rw [e]
  refine bd_one.add (((bd_mul ha hb h (bd_star hy)).smul _).mono (le_of_eq ?_))
  rw [mul_one, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]

theorem LFam.sep' (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {ν : F} {τ : F → Q F a b} (L : LFam ν τ)
    (hν0 : ν ≠ 0) {r r' : F} (hr : ‖r‖ ≤ 1) (hr' : ‖r'‖ ≤ 1) {x x' g : Q F a b}
    (hx : Bd ‖ν‖ (x - τ r)) (hx' : Bd ‖ν‖ (x' - τ r')) (hg : Bd 1 g) (hg1 : nrd g = 1) (e : x' = g * x) :
    ‖r' - r‖ ≤ ‖ν‖ := by
  refine L.sep r r' hr hr' ?_
  have h1 : Bd ‖nrd (τ r)‖ (τ r' - g * τ r) := by
    rw [L.nrd_eq, show τ r' - g * τ r = g * (x - τ r) - (x' - τ r') by rw [e, mul_sub]; abel]
    exact Bd.sub (by simpa using bd_mul ha hb hg hx) hx'
  have h2 := bd_mul1 ha hb (bd_mul_qinv ha hb (bd_mul1 ha hb hg (L.bd r hr))
    (by rwa [nrd_mul, hg1, one_mul, L.nrd_eq]) (by rwa [nrd_mul, hg1, one_mul])) hg
  have e2 : τ r' * qinv (g * τ r) * g = τ r' * qinv (τ r) := by
    rw [qinv, qinv, nrd_mul, hg1, one_mul, star_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
      mul_assoc, QF.Algebra.star_mul_self', hg1, QF.Algebra.sc_one, mul_one, mul_smul_comm]
  rwa [e2] at h2

end Loc

/-! ### Global realization -/

variable {K : Type} [Field K] [NumberField K] {X : Ctx K}

/-- Strong approximation in the form needed. -/
theorem exists_near_mul (hS : (X.sys ∅).Strong) (V : Finset (Place K)) {ν : K} (hν0 : ν ≠ 0)
    {y : X.D} (hy : nrd y = ν) (τ : ∀ v, X.Dv v) (hτ : ∀ v ∈ V, nrd (τ v) = emb v ν) :
    ∃ x : X.D, nrd x = ν ∧ (∀ v ∈ V, Bd (nv v ν) (X.loc v x - τ v)) ∧
      ∀ v ∉ V, At v 1 y → At v 1 x := by
  have hy0 : ∀ v, nrd (X.loc v y) ≠ 0 := fun v => by
    rw [Ctx.nrd_loc, hy]; exact (map_ne_zero _).2 hν0
  let g : ∀ v, X.Gv v := fun v => if hv : v ∈ V then ⟨τ v * qinv (X.loc v y), by
    rw [nrd_mul, nrd_qinv, hτ v hv, Ctx.nrd_loc, hy]
    exact mul_inv_cancel₀ ((map_ne_zero _).2 hν0)⟩ else 1
  have hg : ∀ v ∈ V, (g v).val * X.loc v y = τ v := fun v hv => by
    simp only [g, dif_pos hv]; rw [mul_assoc, qinv_mul (hy0 v), mul_one]
  choose s hs hsb using fun v : Place K => exists_conj_bd (g v).val (X.loc v y) (nv_pos v hν0)
  obtain ⟨n, hn⟩ := exists_common V (fun v n => ‖pi v‖ ^ n ≤ s v)
    (fun v _ _ h h' => (pow_pi_anti v h).trans h') fun v _ => exists_pow_pi_le v (hs v)
  obtain ⟨r, hr, hr'⟩ := hS (outOf ∅ V) (fun v => g v.1) n
  refine ⟨r.val * y, by rw [nrd_mul, r.norm_eq, one_mul, hy], fun v hv => ?_, fun v hv h => ?_⟩
  · have h1 : Bd (‖pi v‖ ^ n) (((g v)⁻¹ * X.toLoc v r).val - 1) :=
      (hr ⟨v, notMem_empty v⟩ (mem_outOf.2 hv)).2
    have h2 := hsb v _ (h1.mono (hn v hv))
    have e : (g v).val * (((g v)⁻¹ * X.toLoc v r).val - 1) * X.loc v y =
        X.loc v (r.val * y) - τ v := by
      rw [mul_sub, sub_mul, mul_one, hg v hv, ← SL1.val_mul, mul_inv_cancel_left, map_mul]; rfl
    rwa [e] at h2
  · exact (toLoc_mem_K_zero.1 (hr' ⟨v, notMem_empty v⟩ (mt mem_outOf.1 hv))).mul1 h

/-- Many integral elements of norm `ν` in distinct left cosets. -/
theorem exists_cosets (hS : (X.sys ∅).Strong) (V : Finset (Place K)) {ν : K} (hν : Itg ν)
    (hν0 : ν ≠ 0) {y : X.D} (hy : nrd y = ν) (hout : ∀ v ∉ V, At v 1 y ∧ nv v ν = 1)
    (τ : ∀ v, Kv v → X.Dv v) (hτ : ∀ v ∈ V, LFam (emb v ν) (τ v)) :
    ∃ G : Finset X.D, nrm ν ≤ G.card ∧ (∀ x ∈ G, InO x ∧ nrd x = ν) ∧ Sep G := by
  obtain ⟨R, hR, hRi, hRs⟩ := exists_res (I := ⊤) top_ne_bot hν.isIntegral hν0
  have hr : ∀ r ∈ R, ∀ v, nv v r ≤ 1 := fun r hr => itg_of_isIntegral (hRi r hr).int
  have hex : ∀ r ∈ R, ∃ x : X.D, nrd x = ν ∧ (∀ v ∈ V, Bd (nv v ν) (X.loc v x - τ v (emb v r))) ∧
      ∀ v ∉ V, At v 1 y → At v 1 x := fun r _ =>
    exists_near_mul hS V hν0 hy (fun v => τ v (emb v r)) fun v hv => (hτ v hv).nrd_eq _
  choose! x hx1 hx2 hx3 using hex
  have hsep : ∀ r ∈ R, ∀ r' ∈ R, ∀ g : X.D, InO g → nrd g = 1 → x r' = g * x r → r = r' := by
    intro r h1 r' h2 g hg hg1 e
    refine hRs r h1 r' h2 ⟨⟨_, Itg.isIntegral fun v => ?_⟩, trivial, rfl⟩
    change ‖emb v ((r - r') / ν)‖ ≤ 1
    rw [map_div₀, norm_div, div_le_one (nv_pos v hν0), map_sub, norm_sub_rev]
    by_cases hv : v ∈ V
    · exact (hτ v hv).sep' (X.ia v) (X.ib v) ((map_ne_zero _).2 hν0) (hr r h1 v) (hr r' h2 v)
        (hx2 r h1 v hv) (hx2 r' h2 v hv) (hg v) (by rw [Ctx.nrd_loc, hg1, map_one])
        (by rw [e, map_mul])
    · rw [(hout v hv).2]; exact nsub_le_of (hr r' h2 v) (hr r h1 v)
  refine ⟨R.image x, ?_, fun z hz => ?_, fun z hz z' hz' g hg hg1 e => ?_⟩
  · rwa [card_image_of_injOn fun r h1 r' h2 e => hsep r h1 r' h2 1
      (fun v => Ctx.at_one v) nrd_one (by rw [one_mul, e])]
  · obtain ⟨r, h1, rfl⟩ := mem_image.1 hz
    refine ⟨fun v => ?_, hx1 r h1⟩
    by_cases hv : v ∈ V
    · have := ((hx2 r h1 v hv).mono (hν v)).add ((hτ v hv).bd _ (hr r h1 v))
      rwa [sub_add_cancel] at this
    · exact hx3 r h1 v hv (hout v hv).1
  · obtain ⟨r, h1, rfl⟩ := mem_image.1 hz
    obtain ⟨r', h2, rfl⟩ := mem_image.1 hz'
    rw [hsep r h1 r' h2 g (inO_of_oq hg) hg1 e]

end

end GapTheory
