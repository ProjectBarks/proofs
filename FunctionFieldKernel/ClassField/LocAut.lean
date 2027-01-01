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

public import FunctionFieldKernel.ClassField.Bi
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Congr

/-! Automorphisms of completions, invariant Newton roots and traces. -/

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

open Polynomial

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L]
attribute [local instance] algC

/-! ### Abstract automorphisms -/

section Abs
variable {E : Type} [Field E] [Algebra F E]

/-- `s` preserves the valuation. -/
def Iso (P : Pl F E) (s : E ≃+* E) : Prop := ∀ x, P.valuation (s x) = P.valuation x

variable {P : Pl F E} {s : E ≃+* E}

theorem Iso.ord (h : Iso P s) (x : E) : P.ord (s x) = P.ord x := by
  rw [TauCeti.Place.ord_def, TauCeti.Place.ord_def, h]

theorem Iso.deep (h : Iso P s) {a : ℤ} {x : E} : Deep P a (s x) ↔ Deep P a x := by
  unfold Deep; rw [h]

theorem Iso.pow (h : Iso P s) (i : ℕ) : Iso P (s ^ i) := fun x => by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ']; exact (h _).trans ih

theorem re_pow_succ (s : E ≃+* E) (i : ℕ) (x : E) : (s ^ (i + 1)) x = s ((s ^ i) x) := by
  rw [pow_succ']; rfl

theorem re_pow_succ' (s : E ≃+* E) (i : ℕ) (x : E) : (s ^ (i + 1)) x = (s ^ i) (s x) := by
  rw [pow_succ]; rfl

theorem re_pow_fix {x : E} (h : s x = x) (i : ℕ) : (s ^ i) x = x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [re_pow_succ, ih, h]

theorem re_comm {t : E ≃+* E} (h : ∀ x, s (t x) = t (s x)) (i : ℕ) (x : E) :
    s ((t ^ i) x) = (t ^ i) (s x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [re_pow_succ, re_pow_succ, h, ih]

/-- Shifting a cyclic family. -/
theorem sum_shift {A : Type} [AddCommGroup A] {n : ℕ} (hn : s ^ n = 1) (f : E → A) (x : E) :
    ∑ i ∈ Finset.range n, f (s ((s ^ i) x)) = ∑ i ∈ Finset.range n, f ((s ^ i) x) := by
  have h1 := Finset.sum_range_succ (fun i => f ((s ^ i) x)) n
  rw [Finset.sum_range_succ', hn, pow_zero] at h1
  simp only [← re_pow_succ]
  exact add_right_cancel h1

theorem prod_shift {A : Type} [CommGroup A] {n : ℕ} (hn : s ^ n = 1) (f : E → A) (x : E) :
    ∏ i ∈ Finset.range n, f (s ((s ^ i) x)) = ∏ i ∈ Finset.range n, f ((s ^ i) x) :=
  sum_shift (A := Additive A) hn f x

/-- The cyclic trace. -/
def tr (s : E ≃+* E) (n : ℕ) (x : E) : E := ∑ i ∈ Finset.range n, (s ^ i) x

theorem tr_sub (s : E ≃+* E) (n : ℕ) (x y : E) : tr s n (x - y) = tr s n x - tr s n y := by
  simp [tr, Finset.sum_sub_distrib]

theorem tr_mul_fix {u : E} (hu : s u = u) (n : ℕ) (x : E) : tr s n (x * u) = tr s n x * u := by
  simp only [tr, map_mul, re_pow_fix hu, Finset.sum_mul]

theorem apply_tr {n : ℕ} (hn : s ^ n = 1) (x : E) : s (tr s n x) = tr s n x := by
  rw [tr, map_sum]; exact sum_shift hn id x

theorem Iso.tr (h : Iso P s) {a : ℤ} {x : E} (hx : Deep P a x) (n : ℕ) : Deep P a (tr s n x) :=
  deep_sum _ fun i _ => (h.pow i).deep.2 hx

theorem exists_tr_ne {n : ℕ} (hn : 0 < n) (hs : orderOf s = n) : ∃ x, tr s n x ≠ 0 := by
  by_contra! h
  have hli : LinearIndependent E fun i : Fin n => ((s ^ (i : ℕ) : E ≃+* E) : E → E) :=
    (linearIndependent_monoidHom E E).comp (fun i : Fin n => ((s ^ (i : ℕ) : E ≃+* E) : E →* E))
      fun i j h => Fin.ext (pow_injOn_Iio_orderOf (x := s) (by rw [hs]; exact i.2)
        (by rw [hs]; exact j.2) (RingEquiv.ext fun y => DFunLike.congr_fun h y))
  refine one_ne_zero (Fintype.linearIndependent_iff.1 hli (fun _ => 1) (funext fun t => ?_) ⟨0, hn⟩)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (s ^ i) t)]
  exact h t

theorem coe_cn (s : E ≃+* E) (n : ℕ) (x : Eˣ) :
    (cn (au s) n x : E) = ∏ i ∈ Finset.range n, (s ^ i) (x : E) := by
  rw [cn_apply, Units.coe_prod]
  simp only [au_pow, coe_au]

theorem au_fix {x : Eˣ} : au s x = x ↔ s x = x := Units.ext_iff

/-- The polynomial `∏ (1 + s^i θ X)`. -/
def npol (s : E ≃+* E) (n : ℕ) (θ : E) : E[X] := ∏ i ∈ Finset.range n, (1 + C ((s ^ i) θ) * X)

theorem eval_npol (s : E ≃+* E) (n : ℕ) (θ t : E) :
    (npol s n θ).eval t = ∏ i ∈ Finset.range n, (1 + (s ^ i) θ * t) := by
  simp [npol, eval_prod]

theorem npol_zero (s : E ≃+* E) (n : ℕ) (θ : E) : (npol s n θ).eval 0 = 1 := by simp [eval_npol]

theorem npol_der (s : E ≃+* E) (n : ℕ) (θ : E) : (npol s n θ).derivative.eval 0 = tr s n θ := by
  induction n with
  | zero => simp [npol, tr]
  | succ n ih =>
    rw [npol, Finset.prod_range_succ, ← npol, derivative_mul, eval_add, eval_mul, eval_mul, ih,
      npol_zero]
    rw [show tr s (n + 1) θ = tr s n θ + (s ^ n) θ from Finset.sum_range_succ _ _]
    simp

theorem npol_int (h : Iso P s) {θ : E} (hθ : Deep P 0 θ) (n : ℕ) :
    ClassField.Nw.DeepP P.valuation 0 (npol s n θ) :=
  ClassField.Nw.DeepP.prod _ fun i _ => by
    have := (ClassField.Nw.DeepP.C (v := P.valuation) ((h.pow i).deep.2 hθ)).mul
      (ClassField.Nw.DeepP.X_sub_C (v := P.valuation) (x := 0) (ClassField.Nw.Deep.zero 0))
    rw [C_0, sub_zero, add_zero] at this
    exact ClassField.Nw.DeepP.one.add this

/-- Uniqueness of Newton roots. -/
theorem newton_unique {f : E[X]} (hf : ClassField.Nw.DeepP P.valuation 0 f) {x₀ x y : E}
    (hx₀ : Deep P 0 x₀) {d : ℤ} (hd0 : 0 ≤ d) (hD : f.derivative.eval x₀ ≠ 0)
    (hd : P.ord (f.derivative.eval x₀) = d) (hx : f.eval x = 0) (hy : f.eval y = 0)
    (hx' : Deep P (d + 1) (x - x₀)) (hy' : Deep P (d + 1) (y - x₀)) : x = y := by
  by_contra hne
  have hxi : Deep P 0 x := by simpa using (hx'.mono (by omega)).add hx₀
  have hder : Deep P (d + 1) (f.derivative.eval x - f.derivative.eval x₀) :=
    hf.derivative.eval_sub hxi hx₀ hx'
  obtain ⟨hD', hd'⟩ := ord_eq_of_deep_sub hD (hd ▸ hder)
  have hdiff : Deep P (d + 1) (y - x) := by simpa using hy'.sub hx'
  have hne' : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hk := hdiff.le hne'
  have ht : Deep P (2 * P.ord (y - x)) _ :=
    hf.taylor hxi (hdiff.mono (by omega)) (deep_ord (v := P) (y - x))
  rw [add_sub_cancel, hx, hy, sub_zero, zero_sub] at ht
  have ht' := ht.neg
  rw [neg_neg] at ht'
  have := ht'.le (mul_ne_zero hD' hne')
  rw [P.ord_mul hD' hne'] at this
  omega

end Abs

/-! ### Newton roots in a completion -/

/-- A Newton root near `x₀`, fixed by every isometry that fixes `f` and `x₀`. -/
theorem newton_fix (v : Pl F K) {f : v.Completion[X]}
    (hf : ClassField.Nw.DeepP (cp v).valuation 0 f) {x₀ : v.Completion} (hx₀ : Deep (cp v) 0 x₀)
    (hD : f.derivative.eval x₀ ≠ 0) {d : ℤ} (hd0 : 0 ≤ d) (hd : (cp v).ord (f.derivative.eval x₀) = d)
    (he : Deep (cp v) (2 * d + 1) (f.eval x₀)) :
    ∃ x, f.eval x = 0 ∧ Deep (cp v) (d + 1) (x - x₀) ∧
      ∀ s : v.Completion ≃+* v.Completion, Iso (cp v) s → s x₀ = x₀ →
        (∀ y, f.eval (s y) = s (f.eval y)) → s x = x := by
  obtain ⟨x, hx, hx'⟩ := newtonC v hf hx₀ hd0 (e := d + 1) (by omega)
    (by rw [← hd]; exact (cp v).valuation_eq_exp_neg_ord hD) (he.mono (by omega))
  refine ⟨x, hx, hx', fun s hs h0 hfs => newton_unique hf hx₀ hd0 hD hd ?_ hx ?_ hx'⟩
  · rw [hfs, hx, map_zero]
  · rw [← h0, ← map_sub]; exact hs.deep.2 hx'

/-! ### The action on the completion -/

theorem val_fix {w : Pl F L} {g : Gal(L/K)} (hg : g • w = w) (x : L) :
    w.valuation (g x) = w.valuation x := by
  conv_lhs => rw [← hg]
  exact TauCeti.Place.valuation_smul_apply g w x

/-- `g` as an automorphism over `F`. -/
def gF (g : Gal(L/K)) : L ≃ₐ[F] L :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun c => by
    rw [IsScalarTower.algebraMap_apply F K L]; exact g.commutes _

/-- The action of an element of the decomposition group on the completion. -/
def cAut {w : Pl F L} (g : Gal(L/K)) (hg : g • w = w) : w.Completion ≃+* w.Completion :=
  (TauCeti.Place.completionCongr w w (gF g) (val_fix (K := K) hg)).toRingEquiv

variable {w : Pl F L} {g g' : Gal(L/K)} (hg : g • w = w)

theorem cAut_apply (x : L) : cAut g hg (algebraMap L _ x) = algebraMap L _ (g x) :=
  TauCeti.Place.completionCongr_completionEmbedding (P := w) (Q := w)
    (σ := g.restrictScalars F) (val_fix (K := K) hg) x

theorem cAut_iso : Iso (cp w) (cAut g hg) := fun x => by
  rw [TauCeti.Place.completionPlace_valuation]
  exact
  TauCeti.Place.valuation_completionCongr (P := w) (Q := w) (σ := g.restrictScalars F) (val_fix (K := K) hg) x

theorem au_cAut (x : Lˣ) : au (cAut g hg) (toC w x) = toC w (gal g x) := Units.ext (cAut_apply hg x)

theorem cn_cAut (n : ℕ) (x : Lˣ) : cn (au (cAut g hg)) n (toC w x) = toC w (cn (gal g) n x) :=
  (map_cn _ _ _ (fun x => (au_cAut hg x).symm) n x).symm

theorem eq_of_deep_all {v : Pl F K} {x y : K} (h : ∀ n : ℤ, Deep v n (x - y)) : x = y :=
  sub_eq_zero.1 (by_contra fun h0 => not_deep_succ h0 (h _))

theorem ext_C {s t : w.Completion ≃+* w.Completion} (hs : Iso (cp w) s) (ht : Iso (cp w) t)
    (h : ∀ x : L, s (algebraMap L _ x) = t (algebraMap L _ x)) : s = t := by
  ext x
  refine eq_of_deep_all (v := cp w) fun n => ?_
  obtain ⟨y, hy⟩ := exists_near w x n
  have h1 := hs.deep.2 hy
  have h2 := ht.deep.2 hy
  rw [map_sub] at h1 h2
  rw [h] at h1
  simpa using h1.sub h2

theorem iso_mul {E : Type} [Field E] [Algebra F E] {P : Pl F E} {s t : E ≃+* E} (hs : Iso P s)
    (ht : Iso P t) : Iso P (s * t) := fun x => (hs _).trans (ht x)

theorem iso_one {E : Type} [Field E] [Algebra F E] {P : Pl F E} : Iso P (1 : E ≃+* E) :=
  fun _ => rfl

theorem cAut_pow_apply (i : ℕ) (x : L) :
    (cAut g hg ^ i) (algebraMap L _ x) = algebraMap L _ ((g ^ i) x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [re_pow_succ, ih, cAut_apply, pow_succ']; rfl

theorem cAut_pow_eq_one {i : ℕ} : cAut g hg ^ i = 1 ↔ g ^ i = 1 := by
  constructor
  · intro h
    ext x
    have := cAut_pow_apply hg i x
    rw [h] at this
    exact (algebraMap L w.Completion).injective this.symm
  · intro h
    exact ext_C ((cAut_iso hg).pow i) iso_one fun x => by rw [cAut_pow_apply, h]; rfl

theorem orderOf_cAut : orderOf (cAut g hg) = orderOf g :=
  orderOf_eq_orderOf_iff.2 fun _ => cAut_pow_eq_one hg

theorem cAut_comm (hg' : g' • w = w) (h : g * g' = g' * g) (x : w.Completion) :
    cAut g hg (cAut g' hg' x) = cAut g' hg' (cAut g hg x) := by
  have : cAut g hg * cAut g' hg' = cAut g' hg' * cAut g hg :=
    ext_C (iso_mul (cAut_iso hg) (cAut_iso hg')) (iso_mul (cAut_iso hg') (cAut_iso hg)) fun y => by
      change cAut g hg (cAut g' hg' _) = cAut g' hg' (cAut g hg _)
      simp only [cAut_apply, ← AlgEquiv.mul_apply, h]
  exact DFunLike.congr_fun this x

theorem tr_cAut (n : ℕ) (x : L) : tr (cAut g hg) n (algebraMap L _ x) =
    algebraMap L _ (tr g.toRingEquiv n x) := by
  rw [tr, tr, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cAut_pow_apply]
  congr 1
  clear ‹_›
  induction i with
  | zero => rfl
  | succ i ih => rw [re_pow_succ, ← ih, pow_succ']; rfl

/-- A fixed element of the completion is close to a fixed global element. -/
theorem exists_near_fix {n : ℕ} (hn : 0 < n) (ho : orderOf g = n) {u : w.Completion}
    (hu : cAut g hg u = u) (a : ℤ) :
    ∃ z : L, g z = z ∧ Deep (cp w) a (u - algebraMap L _ z) := by
  have ho' : orderOf g.toRingEquiv = n := (orderOf_toRingEquiv g).trans ho
  obtain ⟨θ, hθ⟩ := exists_tr_ne hn ho'
  have hgn : g.toRingEquiv ^ n = 1 := ho' ▸ pow_orderOf_eq_one _
  have hcn : cAut g hg ^ n = 1 := (cAut_pow_eq_one hg).2 (ho ▸ pow_orderOf_eq_one _)
  set θ' := θ * (tr g.toRingEquiv n θ)⁻¹ with hθ'
  have h1 : tr g.toRingEquiv n θ' = 1 := by
    rw [hθ', tr_mul_fix (by rw [map_inv₀, apply_tr hgn]), mul_inv_cancel₀ hθ]
  obtain ⟨z, hz⟩ := exists_near w u (a - w.ord θ')
  refine ⟨tr g.toRingEquiv n (θ' * z), apply_tr hgn _, ?_⟩
  have h2 := (cAut_iso hg).tr ((deep_ord (v := cp w) (algebraMap L _ θ')).mul hz) n
  rw [ord_C, mul_sub, tr_sub, tr_mul_fix hu, tr_cAut, h1, map_one, one_mul, ← map_mul,
    tr_cAut] at h2
  exact h2.mono (by omega)

end

end ClassField
