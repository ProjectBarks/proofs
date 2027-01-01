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

public import FunctionFieldKernel.Quadratic.Pow

/-! Local norms from quadratic extensions, Hasse's theorem and ascent. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false

namespace Inputs.Quadratic

open ClassField
open KernelCore.Embed (IsNorm Rep nrms mem_nrms isNorm_sq isNorm_of_isSquare isNorm_neg_self)

noncomputable section

open KernelCore.Embed (QG ne_zero_of_not_isSquare rep_of_coords rep_of_isNorm sq_sub_mul_sq_eq_zero
  mem_sup_nrms)

/-! ### Algebra -/

section Alg
variable {K : Type} [Field K]

theorem pws_le_nrms (a : K) : pws 2 Kˣ ≤ nrms a := by
  rintro _ ⟨x, rfl⟩; exact mem_nrms.2 (isNorm_sq a x)

theorem neg_mem_nrms (a : Kˣ) : -a ∈ nrms (a : K) := mem_nrms.2 (isNorm_neg_self _)

theorem nrms_of_pws [NeZero (2 : K)] {a : Kˣ} (h : a ∈ pws 2 Kˣ) (b : Kˣ) : b ∈ nrms (a : K) :=
  mem_nrms.2 (isNorm_of_isSquare a.ne_zero (mem_pws_two.1 h) _)

theorem nrms_comm [NeZero (2 : K)] {a b : Kˣ} (h : b ∈ nrms (a : K)) : a ∈ nrms (b : K) :=
  mem_nrms.2 ((mem_nrms.1 h).comm b.ne_zero)

/-- Changing the first slot by a square. -/
theorem nrms_congr {a a' : Kˣ} (h : a' / a ∈ pws 2 Kˣ) : nrms (a' : K) = nrms (a : K) := by
  obtain ⟨r, hr⟩ := h
  have : a' = a * r ^ 2 := by rw [show r ^ 2 = a' / a from hr, mul_div_cancel]
  subst this
  ext b
  rw [mem_nrms, mem_nrms]
  have hr0 := r.ne_zero
  push_cast
  exact ⟨fun ⟨x, y, h⟩ => ⟨x, r * y, by rw [h]; ring⟩,
    fun ⟨x, y, h⟩ => ⟨x, y / r, by rw [h]; field_simp⟩⟩

theorem self_mem_nrms (hm : (-1 : Kˣ) ∈ pws 2 Kˣ) (a : Kˣ) : a ∈ nrms (a : K) := by
  simpa using mul_mem (neg_mem_nrms a) (pws_le_nrms _ hm)

theorem sup_nrms_of_rep [NeZero (2 : K)] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) {c : Kˣ}
    (h : Rep a c (a * b)) : c ∈ nrms a ⊔ nrms b := by
  by_cases hsa : IsSquare a
  · exact Subgroup.mem_sup_left (mem_nrms.2 (isNorm_of_isSquare ha hsa _))
  by_cases hsb : IsSquare b
  · exact Subgroup.mem_sup_right (mem_nrms.2 (isNorm_of_isSquare hb hsb _))
  obtain ⟨x, y, z, h⟩ := h
  have hm : y ^ 2 - a * z ^ 2 ≠ 0 := fun h0 => by
    obtain ⟨rfl, rfl⟩ := sq_sub_mul_sq_eq_zero hsa h0
    exact hsb ⟨x, mul_left_cancel₀ ha (by linear_combination -h)⟩
  refine mem_sup_nrms.2 ⟨Units.mk0 _ hm * Units.mk0 (-a) (neg_ne_zero.2 ha), ?_, ?_⟩
  · exact IsNorm.mul ⟨y, z, rfl⟩ (isNorm_neg_self a)
  · refine ⟨a * x, a, ?_⟩
    simp only [Units.val_mul, Units.val_mk0]
    linear_combination (-a) * h

/-- A quadratic extension in odd characteristic is separable. -/
theorem sep_two (L : Type) [Field L] [_root_.Algebra K L] [NeZero (2 : K)]
    (h : Module.finrank K L = 2) : _root_.Algebra.IsSeparable K L := by
  haveI : Module.Finite K L := Module.finite_of_finrank_eq_succ h
  rw [← Field.finSepDegree_eq_finrank_iff, h]
  have hd : Field.finSepDegree K L ∣ 2 := h ▸ Field.finSepDegree_dvd_finrank K L
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
  · exfalso
    have : IsPurelyInseparable K L := isPurelyInseparable_of_finSepDegree_eq_one h1
    obtain ⟨q, hq⟩ := ExpChar.exists K
    obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow K L q
    rw [h] at hn
    have hq2 : q ∣ 2 := by
      rcases n with _ | n
      · simp at hn
      · exact hn ▸ dvd_pow_self q n.succ_ne_zero
    cases hq with
    | zero => simp at hn
    | prime hp =>
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hq2
      exact NeZero.ne (2 : K) (by exact_mod_cast CharP.cast_eq_zero K 2)
  · exact h2

/-! ### The extension `K(√f)` -/

/-- `K(√f)`. -/
abbrev QE (f : K) : Type := QuadraticAlgebra K f 0

/-- The element `x + y √f`. -/
def qe (f x y : K) : QE (f : K) := ⟨x, y⟩

@[simp] theorem qe_re (f x y : K) : (qe f x y).re = x := rfl
@[simp] theorem qe_im (f x y : K) : (qe f x y).im = y := rfl

theorem qe_eta {f : K} (z : QE (f : K)) : qe f z.re z.im = z := rfl

theorem qe_eq {f : K} (x y : K) : qe f x y = algebraMap K _ x + algebraMap K _ y * qe f 0 1 := by
  ext <;> simp [qe]

theorem norm_qe (f x y : K) : _root_.Algebra.norm K (qe f x y) = x ^ 2 - f * y ^ 2 := by
  rw [_root_.Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]; simp; ring

theorem rt_mul (f : K) : qe f 0 1 * qe f 0 1 = algebraMap K _ f := by ext <;> simp [qe]

/-- The embedding sending `√f` to `s`. -/
def qlift {A : Type} [CommRing A] [_root_.Algebra K A] {f : K} (s : A)
    (hs : s * s = algebraMap K A f) : QE (f : K) →ₐ[K] A :=
  QuadraticAlgebra.lift ⟨s, by rw [hs, _root_.Algebra.algebraMap_eq_smul_one]; simp⟩

theorem qlift_apply {A : Type} [CommRing A] [_root_.Algebra K A] {f : K} (s : A)
    (hs : s * s = algebraMap K A f) (x y : K) :
    qlift s hs (qe f x y) = algebraMap K A x + algebraMap K A y * s := by
  simp [qlift, qe, _root_.Algebra.smul_def]

theorem rt_map {A : Type} [CommRing A] [_root_.Algebra K A] {f : K} (ρ : QE (f : K) →ₐ[K] A) :
    ρ (qe f 0 1) * ρ (qe f 0 1) = algebraMap K A f := by rw [← map_mul, rt_mul, ρ.commutes]

theorem rep_of_QE [NeZero (2 : K)] {a b f : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsNorm (algebraMap K (QE (f : K)) a) (algebraMap K (QE (f : K)) b)) : Rep a b f := by
  obtain ⟨⟨u₀, u₁⟩, ⟨w₀, w₁⟩, h⟩ := h
  simp only [sq, QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im] at h
  obtain ⟨h0, h1⟩ := h
  refine rep_of_coords (u₀ := u₀) (u₁ := u₁) (w₀ := w₀) (w₁ := w₁) ha hb
    (by linear_combination h0) (neg_eq_zero.1 (KernelCore.eq_zero_of_add_self ?_))
  linear_combination h1

section Fld
variable {f : K} [Fact (¬ IsSquare f)]

theorem rank_QE : Module.finrank K (QE (f : K)) = 2 := QuadraticAlgebra.finrank_eq_two _ _

instance [NeZero (2 : K)] : _root_.Algebra.IsSeparable K (QE (f : K)) := sep_two _ rank_QE
instance [NeZero (2 : K)] : NeZero (2 : QE (f : K)) := KernelCore.neZero_two_map (algebraMap K _)
instance {F : Type} [Field F] [_root_.Algebra F K] [FF F K] : FF F (QE (f : K)) := ff_ext F K _

theorem range_nrm_QE : (nrm K (QE (f : K))).range = nrms f := by
  ext b
  rw [mem_nrms]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z : QE (f : K)).re, (z : QE (f : K)).im, norm_qe f _ _⟩
  · rintro ⟨x, y, h⟩
    have h0 : qe f x y ≠ 0 := fun h0 => b.ne_zero (by rw [h, ← norm_qe, h0, _root_.Algebra.norm_zero])
    exact ⟨Units.mk0 _ h0, Units.ext ((norm_qe f x y).trans h.symm)⟩

variable (g : Kˣ) [Fact (¬ IsSquare (g : K))] in
/-- `√g` as a unit. -/
def rtU : (QE (g : K))ˣ :=
  Units.mk0 (qe (g : K) 0 1) fun h => by simpa [qe] using congrArg QuadraticAlgebra.im h

theorem rtU_sq {g : Kˣ} [Fact (¬ IsSquare (g : K))] : rtU g ^ 2 = inc K (QE (g : K)) g :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, sq]; exact rt_mul (g : K))

theorem inc_mem_pws {g : Kˣ} [Fact (¬ IsSquare (g : K))] : inc K (QE (g : K)) g ∈ pws 2 _ :=
  ⟨rtU g, rtU_sq⟩

end Fld
end Alg

/-! ### Local norms -/

variable {F K L : Type} [Field F] [Field K] [_root_.Algebra F K] [Field L] [_root_.Algebra F L]
  [_root_.Algebra K L] [IsScalarTower F K L] [FiniteDimensional K L]
attribute [local instance] algC

/-- Local norms from `K(√a)` at `v`. -/
def lnm (v : Pl F K) (a : K) : Subgroup Kˣ := nrms a ⊔ lsq v

variable {v : Pl F K}

theorem nrms_le_lnm {a : K} : nrms a ≤ lnm v a := le_sup_left
theorem lsq_le_lnm {a : K} : lsq v ≤ lnm v a := le_sup_right
theorem pws_le_lnm {a : K} : pws 2 Kˣ ≤ lnm v a := pws_le_lpow.trans le_sup_right

theorem mem_lnm {a : K} {b : Kˣ} : b ∈ lnm v a ↔ ∃ m ∈ nrms a, b / m ∈ cong {v} 1 := by
  rw [lnm, lsq, lpow, ← sup_assoc, sup_eq_left.2 (pws_le_nrms a), mem_sup_iff']

theorem lnm_C [NeZero (2 : K)] (a : v.Completion) : lnm (cp v) a = nrms a :=
  sup_eq_left.2 ((lpow_C two_pos two_cast_ne).le.trans (pws_le_nrms a))

/-- A global norm close to a given local norm. -/
theorem exists_nrms_near (a : K) {b : v.Completionˣ} (hb : b ∈ nrms (algebraMap K _ a)) (e : ℕ) :
    ∃ m ∈ nrms a, b / toC v m ∈ cC v e := by
  obtain ⟨X, Y, hXY⟩ := mem_nrms.1 hb
  set A := algebraMap K v.Completion a
  let g : (Bool → v.Completion) → v.Completion := fun c => c true * c true + -(A * (c false * c false))
  have hg : Cont v g := ((Cont.proj true).mul (Cont.proj true)).add
    ((Cont.const A).mul ((Cont.proj false).mul (Cont.proj false))).neg
  let c : Bool → v.Completion := fun i => cond i X Y
  have hgc : g c = b := by rw [hXY]; simp [g, c]; ring
  obtain ⟨d, hd⟩ := hg c ((cp v).ord b + (max e 1 : ℕ))
  choose z hz using fun i => exists_near v (c i) d
  have h := hd (fun i => algebraMap K _ (z i)) fun i => dswap (hz i)
  have hgz : g (fun i => algebraMap K _ (z i)) =
      algebraMap K v.Completion (z true ^ 2 - a * z false ^ 2) := by simp [g, A]; ring
  rw [hgc, hgz] at h
  have h1 : (1 : ℤ) ≤ (max e 1 : ℕ) := by exact_mod_cast le_max_right e 1
  obtain ⟨h0, ho⟩ := ord_eq_of_deep_sub b.ne_zero (h.mono (by omega))
  refine ⟨Units.mk0 _ fun h' => h0 (by rw [h', map_zero]), mem_nrms.2 ⟨_, _, rfl⟩,
    div_cong ?_⟩
  rw [coe_toC, Units.val_mk0, ho]
  exact dswap h

theorem toC_mem_nrms [NeZero (2 : K)] {a : K} {b : Kˣ} :
    toC v b ∈ nrms (algebraMap K v.Completion a) ↔ b ∈ lnm v a := by
  constructor
  · intro h
    obtain ⟨m, hm, h⟩ := exists_nrms_near a h 1
    exact mem_lnm.2 ⟨m, hm, toC_mem_cC.1 (by rwa [map_div])⟩
  · intro h
    obtain ⟨m, hm, h⟩ := mem_lnm.1 h
    rw [← lnm_C]
    exact mem_lnm.2 ⟨toC v m, mem_nrms.2 ((mem_nrms.1 hm).map _), by
      rw [← map_div]; exact toC_mem_cC.2 h⟩

theorem isNorm_C [NeZero (2 : K)] (a : K) (b : Kˣ) :
    IsNorm (algebraMap K v.Completion a) (algebraMap K v.Completion b) ↔ b ∈ lnm v a := by
  rw [← toC_mem_nrms, mem_nrms, coe_toC]

section Two
variable [NeZero (2 : K)]

instance : NeZero (2 : v.Completion) := KernelCore.neZero_two_map (algebraMap K _)

theorem toC_lnm {a b : Kˣ} : toC v b ∈ nrms ((toC v a : v.Completionˣ) : v.Completion) ↔
    b ∈ lnm v a := toC_mem_nrms

theorem lnm_of_lsq {a : Kˣ} (h : a ∈ lsq v) (b : Kˣ) : b ∈ lnm v a :=
  toC_lnm.1 (nrms_of_pws ((toC_mem_pws two_pos two_cast_ne).2 h) _)

theorem lnm_comm {a b : Kˣ} (h : b ∈ lnm v a) : a ∈ lnm v b :=
  toC_lnm.1 (nrms_comm (toC_lnm.2 h))

theorem lnm_congr {a a' : Kˣ} (h : a' / a ∈ lsq v) : lnm v a' = lnm v a := by
  have := nrms_congr (a := toC v a) (a' := toC v a') (by
    rw [← map_div]; exact (toC_mem_pws two_pos two_cast_ne).2 h)
  ext b
  rw [← toC_lnm, ← toC_lnm, this]

theorem lnm_congr' {a a' : Kˣ} (h : a' * a ∈ lsq v) : lnm v a' = lnm v a :=
  lnm_congr ((mul_mem_iff_div_mem pws_le_lpow _ _).1 h)

end Two

/-! ### Transfer to an extension -/

theorem inc_cong {w : Pl F L} {e : ℕ} {x : Kˣ} (h : x ∈ cong {dn K w} e) :
    inc K L x ∈ cong {w} e :=
  cong_single (inc_mem_cong h) (mem_up.2 (Finset.mem_singleton_self _))

theorem inc_lpow {w : Pl F L} {n : ℕ} {x : Kˣ} (h : x ∈ lpow n (dn K w)) :
    inc K L x ∈ lpow n w := by
  obtain ⟨r, hr⟩ := mem_lpow.1 h
  exact mem_lpow.2 ⟨inc K L r, by rw [← map_pow, ← map_div]; exact inc_cong hr⟩

theorem inc_nrms {a : K} {b : Kˣ} (h : b ∈ nrms a) : inc K L b ∈ nrms (algebraMap K L a) :=
  mem_nrms.2 ((mem_nrms.1 h).map _)

theorem inc_lnm {w : Pl F L} {a : K} {b : Kˣ} (h : b ∈ lnm (dn K w) a) :
    inc K L b ∈ lnm w (algebraMap K L a) := by
  obtain ⟨m, hm, h⟩ := mem_lnm.1 h
  exact mem_lnm.2 ⟨inc K L m, inc_nrms hm, by rw [← map_div]; exact inc_cong h⟩

/-! ### Places in `K(√f)` -/

section QPl
variable {f : Kˣ} [Fact (¬ IsSquare (f : K))] [NeZero (2 : K)]

theorem two_dvd_ord_of_ram {w : Pl F (QE (f : K))} (h : ram K w = 1) : f ∈ evn (dn K w) := by
  have := dvd_ord_of_lpow (pws_le_lpow (v := w) (inc_mem_pws (g := f)))
  rw [coe_inc, ord_alg, h] at this
  exact even_iff_two_dvd.2 (by simpa using this)

variable [FF F K]

/-- In a quadratic extension an embedding into the completion means splitting. -/
theorem split_of_emb (ρ : QE (f : K) →ₐ[K] v.Completion) : Split (QE (f : K)) v := by
  rw [split_iff_card, rank_QE]
  refine le_antisymm (rank_QE (f := (f : K)) ▸ card_fib_le v) ?_
  have hs := rt_map ρ
  have hs' : -ρ (qe (f : K) 0 1) * -ρ (qe (f : K) 0 1) = algebraMap K _ (f : K) := by rw [neg_mul_neg, hs]
  let σ := qlift _ hs'
  have hσ : σ (qe (f : K) 0 1) = -ρ (qe (f : K) 0 1) := by simp [σ, qlift_apply]
  have hne : embPl ρ ≠ embPl σ := fun e => by
    have := hσ
    rw [← embPl_inj e] at this
    have h0 := KernelCore.eq_zero_of_add_self (eq_neg_iff_add_eq_zero.1 this)
    rw [h0, mul_zero] at hs
    exact (map_ne_zero _).2 f.ne_zero hs.symm
  exact Finset.one_lt_card.2 ⟨_, mem_fib.2 (dn_embPl ρ), _, mem_fib.2 (dn_embPl σ), hne⟩

theorem split_QE : Split (QE (f : K)) v ↔ f ∈ lsq v := by
  constructor
  · intro h
    obtain ⟨ρ, -⟩ := exists_emb (dn_abv (L := QE (f : K)) v) (ram_of_split h (dn_abv v))
      (ine_of_split h (dn_abv v))
    exact (isSquare_C f).1 ⟨_, (rt_map ρ).symm⟩
  · intro h
    obtain ⟨s, hs⟩ := (isSquare_C f).2 h
    exact split_of_emb (qlift s hs.symm)

/-- Hasse's norm theorem for quadratic extensions. -/
theorem hasse_QE [Finite F] {b : Kˣ} (h : ∀ v : Pl F K, b ∈ lnm v f) : b ∈ nrms (f : K) := by
  rw [← range_nrm_QE]
  refine hasse (F := F) b fun v => ?_
  obtain ⟨m, hm, hb⟩ := mem_lnm.1 (h v)
  obtain ⟨z, rfl⟩ : m ∈ (nrm K (QE (f : K))).range := (range_nrm_QE (f := (f : K))).symm ▸ hm
  rw [← div_mul_cancel (toC v b) (toC v (nrm K (QE (f : K)) z))]
  refine mul_mem ?_ (nrm_mem_lnrm v z)
  obtain ⟨s, hs⟩ := cC_le_pws two_pos two_cast_ne (toC_mem_cC.2 hb)
  rw [map_div] at hs
  rw [← hs]
  refine mem_lnrm.2 ⟨algebraMap _ _ (s : v.Completion), ?_⟩
  rw [_root_.Algebra.norm_algebraMap, Module.finrank_baseChange, rank_QE (f := (f : K))]; rfl

/-- Above a place where `f` is not a square, the image of `Kˣ` has at most two square
classes. -/
theorem idx2_up [Finite F] (w : Pl F (QE (f : K))) (hf : f ∉ lsq (dn K w)) :
    Idx2 ((lsq w).comap (inc K (QE (f : K)))) ⊤ := by
  intro a _ b _ ha hb
  have hup : ∀ c ∈ lsq (dn K w), inc K (QE (f : K)) c ∈ lsq w := fun c => inc_lpow
  rw [Subgroup.mem_comap] at ha hb ⊢
  rw [map_mul]
  by_cases he : f ∈ evn (dn K w)
  · have key : ∀ c ∈ evn (dn K w), inc K (QE (f : K)) c ∈ lsq w := fun c hc => by
      by_cases h : c ∈ lsq (dn K w)
      · exact hup c h
      · have := hup _ (idx2_lsq c hc f he h hf)
        rw [map_mul] at this
        exact (Subgroup.mul_mem_cancel_right _ (pws_le_lpow inc_mem_pws)).1 this
    rw [← map_mul]
    exact key _ (idx2_evn a trivial b trivial (fun h => ha (key a h)) fun h => hb (key b h))
  · have h1 : ram K w ≠ 1 := fun h => he (two_dvd_ord_of_ram h)
    have h2 : ram K w = 2 := by
      have := ram_le (K := K) w
      have := ram_pos (K := K) w
      rw [rank_QE] at *; omega
    have key : ∀ c : Kˣ, inc K (QE (f : K)) c ∈ evn w := fun c => by
      rw [mem_evn, ord_inc, h2]; exact even_two_mul _
    exact idx2_lsq _ (key a) _ (key b) ha hb

end QPl

variable [FF F K] [Finite F] [NeZero (2 : K)]

/-- **Hasse's norm theorem** for `x² - a y²`. -/
theorem hasse_nrms (a b : Kˣ) (h : ∀ v : Pl F K, b ∈ lnm v a) : b ∈ nrms (a : K) := by
  by_cases ha : a ∈ pws 2 Kˣ
  · exact nrms_of_pws ha b
  have : Fact (¬ IsSquare (a : K)) := ⟨fun h => ha (mem_pws_two.2 h)⟩
  exact hasse_QE h

/-- **The embedding criterion.** -/
theorem rep_crit (hm : (-1 : Kˣ) ∈ pws 2 Kˣ) (a b f : Kˣ) (hf : ¬ IsSquare (f : K))
    (h : ∀ v : Pl F K, b ∉ lnm v a → f ∉ lsq v) : Rep (a : K) b f := by
  have : Fact (¬ IsSquare (f : K)) := ⟨hf⟩
  have hm' : (-1 : (QE (f : K))ˣ) ∈ pws 2 _ := by
    obtain ⟨r, hr⟩ := mem_pws_two.1 hm
    exact mem_pws_two.2 ⟨algebraMap K _ r, by rw [← map_mul, ← hr]; simp⟩
  refine rep_of_QE a.ne_zero b.ne_zero (mem_nrms.1 (hasse_nrms (F := F) (inc K (QE (f : K)) a)
    (inc K (QE (f : K)) b) fun w => ?_))
  by_cases hab : b ∈ lnm (dn K w) a
  · exact inc_lnm hab
  rcases (idx2_up w (h _ hab)).or (x := a) (y := b) trivial trivial with h | h | h
  · exact lnm_of_lsq h _
  · exact lsq_le_lnm h
  · rw [Subgroup.mem_comap, map_mul] at h
    exact (Subgroup.mul_mem_cancel_left _ (nrms_le_lnm (self_mem_nrms hm' _))).1 (lsq_le_lnm h)

/-- **The binorm principle.** -/
theorem binorm (hm : (-1 : Kˣ) ∈ pws 2 Kˣ) (a b c : Kˣ)
    (h : ∀ v : Pl F K, c ∈ lnm v a ⊔ lnm v b) : c ∈ nrms (a : K) ⊔ nrms (b : K) := by
  have key : ∀ v : Pl F K, a * b ∈ lsq v → c ∈ lnm v a := fun v hv => by
    have := h v
    rwa [← lnm_congr' hv, sup_idem] at this
  by_cases hab : a * b ∈ pws 2 Kˣ
  · exact Subgroup.mem_sup_left (hasse_nrms a c fun v => key v (pws_le_lpow hab))
  exact sup_nrms_of_rep a.ne_zero b.ne_zero (rep_crit (F := F) hm a c (a * b)
    (fun h => hab (mem_pws_two.2 h)) fun v hv hs => hv (key v hs))

end

end Inputs.Quadratic
