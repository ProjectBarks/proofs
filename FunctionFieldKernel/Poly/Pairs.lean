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

public import FunctionFieldKernel.Poly.Quad

/-!
# The concrete family `f₁ = f₀ + R g`, `f₂ = Pʲ + c² f₁`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Polys

open Finset Real Polynomial CleanPairs Mon
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F]

/-- Monic irreducible polynomials. -/
def IsPl (v : F[X]) : Prop := Irreducible v ∧ v.Monic

lemma part_eq {M x : F[X]} (hx : x.Monic) (h : IsCoprime x M) : part M x = x :=
  eq_of_monic_of_associated (part_monic M x) hx
    (associated_of_dvd_dvd (part_dvd M x) ((dvd_part hx.ne_zero h).2 dvd_rfl))

lemma coe_modQ {Q : Finset F[X]} (hQ : ∀ v ∈ Q, IsPl v) : (modQ Q : F[X]) = ∏ v ∈ Q, v := by
  rw [modQ, SubmonoidClass.coe_finsetProd]
  exact prod_congr rfl fun v hv => coe_of_monic (hQ v hv).2

lemma cop_modQ' {Q : Finset F[X]} (hQ : ∀ v ∈ Q, IsPl v) {a : F[X]}
    (h : IsCoprime a (modQ Q : F[X])) {v : F[X]} (hv : v ∈ Q) : ¬ v ∣ a :=
  not_dvd_of_cop (hQ v hv).1 (h.of_isCoprime_of_dvd_right (dvd_modQ hQ hv))

lemma exists_chi (hF : ringChar F ≠ 2) {v : F[X]} (hv : Irreducible v) (x : ZMod 2) :
    ∃ r : F[X], ¬ v ∣ r ∧ chi v r = x := by
  rcases zmod2_cases x with rfl | rfl
  · exact ⟨1, fun h => hv.not_isUnit (isUnit_of_dvd_one h), chi_eq_zero.2 (resSq_one v)⟩
  · obtain ⟨r, h1, h2⟩ := exists_nonsq hF hv
    exact ⟨r, h1, by rw [chi, ite_eq_right h2]⟩

lemma chi_one (v : F[X]) : chi v 1 = 0 := chi_eq_zero.2 (resSq_one v)

lemma chi_sq (v a : F[X]) : chi v (a * a) = 0 := chi_eq_zero.2 ⟨a, by simp⟩

lemma IsPl.not_dvd {v w : F[X]} (hv : IsPl v) (hw : IsPl w) (h : v ≠ w) : ¬ v ∣ w :=
  fun hd => h (eq_of_monic_of_associated hv.2 hw.2 (hv.1.associated_of_dvd hw.1 hd))

lemma IsPl.not_dvd_pow {v a : F[X]} (hv : IsPl v) (h : ¬ v ∣ a) (n : ℕ) : ¬ v ∣ a ^ n :=
  fun hd => h (hv.1.prime.dvd_of_dvd_pow hd)

lemma cop_congr {a b M : F[X]} (h : M ∣ a - b) (hb : IsCoprime b M) : IsCoprime a M := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨s, t, hst⟩ := hb
  exact ⟨s, t - s * k, by linear_combination hst + s * hk⟩

/-- Fixed data of the family. -/
structure Cfg (F : Type) [Field F] where
  /-- The finite place of `S`. -/
  P : F[X]
  /-- Places where the discriminant must be a nonsquare. -/
  Ram : Finset F[X]
  /-- The detecting places. -/
  Q : Finset F[X]
  /-- A nonsquare constant. -/
  ε : F

namespace Cfg

variable (K : Cfg F)

structure Ok : Prop where
  char : ringChar F ≠ 2
  five : 5 ≤ qq F
  hP : IsPl K.P
  hRam : ∀ w ∈ K.Ram, IsPl w
  hQ : ∀ v ∈ K.Q, IsPl v
  P_Ram : K.P ∉ K.Ram
  P_Q : K.P ∉ K.Q
  disj : Disjoint K.Ram K.Q
  hε : ¬ IsSquare K.ε

/-- All fixed places. -/
def T : Finset F[X] := insert K.P (K.Ram ∪ K.Q)

/-- The modulus. -/
def R : Mon F := modQ K.T

/-- The places of `T` other than `P`, which must divide `c`. -/
def c₀ : F[X] := modQ (K.Ram ∪ K.Q)

variable {K}

lemma Ok.hT (H : K.Ok) : ∀ v ∈ K.T, IsPl v := fun v hv => by
  rcases mem_insert.1 hv with rfl | hv
  · exact H.hP
  · exact (mem_union.1 hv).elim (H.hRam v) (H.hQ v)

lemma P_mem : K.P ∈ K.T := mem_insert_self _ _

lemma mem_T_of_Q {v : F[X]} (hv : v ∈ K.Q) : v ∈ K.T := mem_insert_of_mem (mem_union_right _ hv)

lemma mem_T_of_Ram {v : F[X]} (hv : v ∈ K.Ram) : v ∈ K.T :=
  mem_insert_of_mem (mem_union_left _ hv)

lemma Ok.dvd_R (H : K.Ok) {v : F[X]} (hv : v ∈ K.T) : v ∣ (K.R : F[X]) := dvd_modQ H.hT hv

/-- The detector. -/
def Ok.det (H : K.Ok) : Detector F ((K.Q → ZMod 2) ⧸ D0 K.Q K.ε K.P) :=
  quadDet K.Q H.hQ (D0 K.Q K.ε K.P)

lemma Ok.det_pow (H : K.Ok) (j : ℕ) : H.det.det (K.P ^ j) = 0 := by
  refine (quadDet_eq_zero _ _ _).2 (chis_mem_D0 H.hQ H.hε H.hP.2.ne_zero (pow_ne_zero _ H.hP.2.ne_zero)
    (fun v hv => (H.hQ v hv).not_dvd H.hP fun e => H.P_Q (e ▸ hv)) fun p hp hd => ?_)
  exact hp.prime.dvd_of_dvd_pow hd

/-- The prescribed symbol of the discriminant. -/
def want (K : Cfg F) (v : F[X]) : ZMod 2 := if v ∈ K.Ram then 1 else 0

/-- Admissible variable data. -/
structure Var (K : Cfg F) (c : F[X]) (j d : ℕ) : Prop where
  hc : c.Monic
  cP : ¬ K.P ∣ c
  cdvd : ∀ v ∈ K.Ram ∪ K.Q, v ∣ c
  j_pos : 1 ≤ j
  lt : j * K.P.natDegree < d + (K.R : F[X]).natDegree + 2 * c.natDegree

variable {c : F[X]} {j d : ℕ}

lemma Ok.exists_f₀ (H : K.Ok) (V : K.Var c j d) : ∃ f₀ : F[X], f₀.degree < K.R.deg ∧
    IsCoprime f₀ (K.R : F[X]) ∧ IsCoprime (K.P ^ j + c ^ 2 * f₀) (K.R : F[X]) ∧
    ∀ v ∈ K.T, chi v (f₀ * (K.P ^ j + c ^ 2 * f₀)) = K.want v := by
  have key : ∀ v : F[X], ∃ r : F[X], v ∈ K.T → ¬ v ∣ r ∧ ¬ v ∣ K.P ^ j + c ^ 2 * r ∧
      chi v (r * (K.P ^ j + c ^ 2 * r)) = K.want v := fun v => by
    by_cases hv : v ∈ K.T
    swap
    · exact ⟨0, fun h => absurd h hv⟩
    have hvi := (H.hT v hv).1
    rcases mem_insert.1 hv with rfl | hv'
    · have e : K.P ∣ K.P ^ j + c ^ 2 * 1 - c * c := by
        rw [show K.P ^ j + c ^ 2 * 1 - c * c = K.P ^ j by ring]
        exact dvd_pow_self _ (by have := V.j_pos; omega)
      have h2 : ¬ K.P ∣ K.P ^ j + c ^ 2 * 1 := fun h =>
        (hvi.prime.dvd_or_dvd ((dvd_iff_dvd_of_dvd_sub e).1 h)).elim V.cP V.cP
      refine ⟨1, fun _ => ⟨fun h => hvi.not_isUnit (isUnit_of_dvd_one h), h2, ?_⟩⟩
      rw [one_mul, chi_congr e, chi_sq, want, ite_eq_right H.P_Ram]
    · have hne : v ≠ K.P := fun e => (mem_union.1 hv').elim (fun h => H.P_Ram (e ▸ h))
        fun h => H.P_Q (e ▸ h)
      have hA : ¬ v ∣ K.P ^ j := (H.hT v hv).not_dvd_pow ((H.hT v hv).not_dvd H.hP hne) j
      obtain ⟨r, hr, hrx⟩ := exists_chi H.char hvi (K.want v)
      have hrA : ¬ v ∣ r * K.P ^ j := fun h => (hvi.prime.dvd_or_dvd h).elim hr hA
      have e : v ∣ K.P ^ j + c ^ 2 * (r * K.P ^ j) - K.P ^ j := by
        rw [add_sub_cancel_left]
        exact dvd_mul_of_dvd_left ((V.cdvd v hv').trans (dvd_pow_self _ two_ne_zero)) _
      refine ⟨r * K.P ^ j, fun _ => ⟨hrA, fun h => hA ((dvd_iff_dvd_of_dvd_sub e).1 h), ?_⟩⟩
      rw [chi_congr (show v ∣ r * K.P ^ j * (K.P ^ j + c ^ 2 * (r * K.P ^ j)) -
          r * (K.P ^ j * K.P ^ j) by convert dvd_mul_of_dvd_right e (r * K.P ^ j) using 1; ring),
        chi_mul hvi hr (fun h => (hvi.prime.dvd_or_dvd h).elim hA hA), chi_sq, add_zero, hrx]
  choose r hr using key
  obtain ⟨y, hy⟩ := crt_many K.T H.hT r
  have e1 : ∀ v ∈ K.T, v ∣ y %ₘ (K.R : F[X]) - r v := fun v hv => by
    convert dvd_add ((H.dvd_R hv).trans (res_dvd K.R y)) (hy v hv) using 1; ring
  have e2 : ∀ v ∈ K.T, v ∣ K.P ^ j + c ^ 2 * (y %ₘ (K.R : F[X])) - (K.P ^ j + c ^ 2 * r v) :=
    fun v hv => by convert dvd_mul_of_dvd_right (e1 v hv) (c ^ 2) using 1; ring
  refine ⟨_, res_lt K.R y, cop_modQ H.hT fun v hv h => (hr v hv).1 ((dvd_iff_dvd_of_dvd_sub (e1 v hv)).1 h),
    cop_modQ H.hT fun v hv h => (hr v hv).2.1 ((dvd_iff_dvd_of_dvd_sub (e2 v hv)).1 h),
    fun v hv => ?_⟩
  rw [← (hr v hv).2.2]
  refine chi_congr ?_
  convert dvd_add (dvd_mul_of_dvd_left (e1 v hv) (K.P ^ j + c ^ 2 * (y %ₘ (K.R : F[X]))))
    (dvd_mul_of_dvd_right (e2 v hv) (r v)) using 1
  ring

end Cfg

/-- The first form. -/
def f₁ (R f₀ : F[X]) (d : ℕ) (u : F[X]) : F[X] := f₀ + R * (X ^ d + u)

/-- The second form. -/
def f₂ (A c f : F[X]) : F[X] := A + c ^ 2 * f

lemma f₁_spec {R : Mon F} {f₀ u : F[X]} {d : ℕ} (h₀ : f₀.degree < R.deg) (hu : u.degree < d) :
    (f₁ R f₀ d u).Monic ∧ (f₁ R f₀ d u).natDegree = d + R.deg := by
  obtain ⟨g1, g2⟩ := shift_spec hu
  have m := R.monic.mul g1
  have hdeg : ((R : F[X]) * (X ^ d + u)).natDegree = d + R.deg := by
    rw [natDegree_mul R.ne g1.ne_zero, g2, add_comm]
  have hlt : f₀.degree < ((R : F[X]) * (X ^ d + u)).degree := by
    rw [degree_eq_natDegree m.ne_zero, hdeg]
    exact h₀.trans_le (by exact_mod_cast Nat.le_add_left _ _)
  exact ⟨m.add_of_right hlt, by rw [f₁, natDegree_add_eq_right_of_degree_lt hlt, hdeg]⟩

lemma f₂_spec {A c f : F[X]} (hc : c.Monic) (hf : f.Monic)
    (h : A.natDegree < f.natDegree + 2 * c.natDegree) :
    (f₂ A c f).Monic ∧ (f₂ A c f).natDegree = f.natDegree + 2 * c.natDegree := by
  have m := (hc.pow 2).mul hf
  have hdeg : (c ^ 2 * f).natDegree = f.natDegree + 2 * c.natDegree := by
    rw [natDegree_mul (hc.pow 2).ne_zero hf.ne_zero, natDegree_pow, add_comm]
  have hlt : A.degree < (c ^ 2 * f).degree :=
    degree_lt_degree (by rw [hdeg]; exact h)
  exact ⟨m.add_of_right hlt, by rw [f₂, natDegree_add_eq_right_of_degree_lt hlt, hdeg]⟩

namespace Cfg

variable {K : Cfg F} {c : F[X]} {j d : ℕ}

/-- The properties of a good member of the family. -/
structure Member (H : K.Ok) (c : F[X]) (j d : ℕ) (g : F[X]) : Prop where
  m₁ : g.Monic
  d₁ : g.natDegree = d + (K.R : F[X]).natDegree
  m₂ : (f₂ (K.P ^ j) c g).Monic
  d₂ : (f₂ (K.P ^ j) c g).natDegree = d + (K.R : F[X]).natDegree + 2 * c.natDegree
  cop₁ : IsCoprime g (K.R : F[X])
  cop₂ : IsCoprime (f₂ (K.P ^ j) c g) (K.R : F[X])
  sqf : Squarefree (g * f₂ (K.P ^ j) c g)
  clean : Clean H.det.det g (f₂ (K.P ^ j) c g)
  split_P : ResSq K.P (g * f₂ (K.P ^ j) c g)
  split_Q : ∀ v ∈ K.Q, ResSq v (g * f₂ (K.P ^ j) c g)
  nonsplit : ∀ w ∈ K.Ram, ¬ ResSq w (g * f₂ (K.P ^ j) c g)

lemma nrm_le {g : F[X]} {d : ℕ} {η : ℝ} (h : (g.natDegree : ℝ) ≤ d * (1 + η)) :
    nrm g ≤ ((qq F : ℝ) ^ d) ^ (1 + η) := by
  rw [nrm, ← rpow_natCast, ← rpow_natCast, ← rpow_mul qq_pos.le]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (by have := two_le_qq (F := F); omega : 1 ≤ qq F)) h

lemma Ok.good (H : K.Ok) (V : K.Var c j d) {η : ℝ}
    (hη : ((d + (K.R : F[X]).natDegree + 2 * c.natDegree : ℕ) : ℝ) ≤ d * (1 + η)) :
    ∃ f₀ : F[X], (std K.R (K.P ^ j) c (f₀ + (K.R : F[X]) * X ^ d) d).Good H.det η ∧
      ∀ u ∈ low d, (std K.R (K.P ^ j) c (f₀ + (K.R : F[X]) * X ^ d) d).f₁ u = f₁ K.R f₀ d u ∧
        (std K.R (K.P ^ j) c (f₀ + (K.R : F[X]) * X ^ d) d).f₂ u = f₂ (K.P ^ j) c (f₁ K.R f₀ d u) ∧
        part K.R (f₁ K.R f₀ d u) = f₁ K.R f₀ d u ∧
        part K.R (f₂ (K.P ^ j) c (f₁ K.R f₀ d u)) = f₂ (K.P ^ j) c (f₁ K.R f₀ d u) ∧
        (Squarefree (f₁ K.R f₀ d u * f₂ (K.P ^ j) c (f₁ K.R f₀ d u)) →
          Clean H.det.det (f₁ K.R f₀ d u) (f₂ (K.P ^ j) c (f₁ K.R f₀ d u)) →
          Member H c j d (f₁ K.R f₀ d u)) := by
  obtain ⟨f₀, h₀, k1, k2, k3⟩ := H.exists_f₀ V
  set I := std (K.R : F[X]) (K.P ^ j) c (f₀ + (K.R : F[X]) * X ^ d) d with hI
  have e1 : ∀ u, f₀ + (K.R : F[X]) * X ^ d + (K.R : F[X]) * u = f₁ K.R f₀ d u := fun u => by rw [f₁]; ring
  have e2 : ∀ u, I.f₂ u = f₂ (K.P ^ j) c (f₁ K.R f₀ d u) := fun u => by rw [hI, std_f₂, e1]; rfl
  have e1' : ∀ u, I.f₁ u = f₁ K.R f₀ d u := e1
  have s1 := fun u (hu : u ∈ low d) => f₁_spec h₀ (mem_low.1 hu)
  have s2 : ∀ u ∈ low d, (f₂ (K.P ^ j) c (f₁ K.R f₀ d u)).Monic ∧
      (f₂ (K.P ^ j) c (f₁ K.R f₀ d u)).natDegree = d + K.R.deg + 2 * c.natDegree := fun u hu => by
    have := f₂_spec (A := K.P ^ j) (f := f₁ K.R f₀ d u) V.hc (s1 u hu).1
      (by rw [natDegree_pow, (s1 u hu).2]; exact V.lt)
    rwa [(s1 u hu).2] at this
  have g1 : ∀ u, (K.R : F[X]) ∣ f₁ K.R f₀ d u - f₀ := fun u => ⟨X ^ d + u, by rw [f₁]; ring⟩
  have g2 : ∀ u, (K.R : F[X]) ∣ f₂ (K.P ^ j) c (f₁ K.R f₀ d u) - (K.P ^ j + c ^ 2 * f₀) :=
    fun u => by convert dvd_mul_of_dvd_right (g1 u) (c ^ 2) using 1; rw [f₂]; ring
  have c1 := fun u => cop_congr (g1 u) k1
  have c2 := fun u => cop_congr (g2 u) k2
  have p1 := fun u (hu : u ∈ low d) => part_eq (s1 u hu).1 (c1 u)
  have p2 := fun u (hu : u ∈ low d) => part_eq (s2 u hu).1 (c2 u)
  have hchi : ∀ u, ∀ v ∈ K.T, chi v (f₁ K.R f₀ d u * f₂ (K.P ^ j) c (f₁ K.R f₀ d u)) = K.want v :=
    fun u v hv => by
      rw [← k3 v hv]
      refine chi_congr ((H.dvd_R hv).trans ?_)
      convert dvd_add (dvd_mul_of_dvd_left (g1 u) (f₂ (K.P ^ j) c (f₁ K.R f₀ d u)))
        (dvd_mul_of_dvd_right (g2 u) f₀) using 1
      ring
  have hsplit : ∀ u, ∀ v ∈ K.Q, ResSq v (f₁ K.R f₀ d u * f₂ (K.P ^ j) c (f₁ K.R f₀ d u)) :=
    fun u v hv => by
      rw [← chi_eq_zero, hchi u v (mem_T_of_Q hv), want, ite_eq_right (disjoint_right.1 H.disj hv)]
  have det2 : ∀ u, H.det.det (f₂ (K.P ^ j) c (f₁ K.R f₀ d u)) = 0 := fun u => by
    rw [← H.det_pow j]
    change ((chis K.Q _ : K.Q → ZMod 2) : (K.Q → ZMod 2) ⧸ D0 K.Q K.ε K.P) = (chis K.Q _ : K.Q → ZMod 2)
    congr 1
    funext v
    refine chi_congr ?_
    rw [f₂, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left ((V.cdvd v (mem_union_right _ v.2)).trans (dvd_pow_self _ two_ne_zero)) _
  have q1 := fun u => cop_modQ H.hQ fun v hv => cop_modQ' H.hT (c1 u) (mem_T_of_Q hv)
  have q2 := fun u => cop_modQ H.hQ fun v hv => cop_modQ' H.hT (c2 u) (mem_T_of_Q hv)
  refine ⟨f₀, ⟨std_hyp (fun p hp h => ?_) (fun p hp hd => ?_) fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩, fun u hu => ⟨e1 u, e2 u, p1 u hu, p2 u hu,
    fun a b => ⟨(s1 u hu).1, (s1 u hu).2, (s2 u hu).1, (s2 u hu).2, c1 u, c2 u, a, b, ?_,
      hsplit u, fun w hw => ?_⟩⟩⟩
  · exfalso
    have h5 : (5 : ℝ) ≤ qq F := by exact_mod_cast H.five
    have : (qq F : ℝ) ≤ nrm p := le_self_pow₀ (by linarith) hp.natDegree_pos.ne'
    linarith
  · exact (hp.prime.dvd_of_dvd_pow hd).trans (H.dvd_R P_mem)
  · rw [e1]; exact ⟨(s1 u hu).1.ne_zero, (s2 u hu).1.ne_zero⟩
  · change nrm (part K.R (I.f₁ u)) ≤ _
    rw [e1', p1 u hu]
    refine nrm_le (le_trans ?_ hη)
    rw [(s1 u hu).2]; exact_mod_cast Nat.le_add_right _ _
  · change nrm (part K.R (I.f₂ u)) ≤ _
    rw [e2, p2 u hu]
    exact nrm_le (by rw [(s2 u hu).2]; exact hη)
  · change H.det.det (part K.R (I.f₁ u)) = 0
    rw [e1', p1 u hu]
    have := H.det.mul _ _ (s1 u hu).1 (s2 u hu).1 (q1 u) (q2 u)
    rw [det2, add_zero] at this
    rw [← this]
    refine (quadDet_eq_zero _ _ _).2 ?_
    rw [show chis K.Q _ = 0 from funext fun v => chi_eq_zero.2 (hsplit u v v.2)]
    exact zero_mem _
  · change H.det.det (part K.R (I.f₂ u)) = 0
    rw [e2, p2 u hu]; exact det2 u
  · rw [← chi_eq_zero, hchi u _ P_mem, want, ite_eq_right H.P_Ram]
  · rw [← chi_eq_zero, hchi u w (mem_T_of_Ram hw), want, ite_eq_left hw]; decide

lemma f₁_inj (R : Mon F) (f₀ : F[X]) (d : ℕ) : Function.Injective (f₁ R f₀ d) := fun u v h =>
  add_left_cancel (mul_left_cancel₀ R.ne (add_left_cancel h))

variable (F) in
/-- **Clean pairs in the concrete family.** -/
theorem clean_pairs : ∃ (m : ℕ) (c₉ η : ℝ), 0 < c₉ ∧ 0 < η ∧
    ∀ (K : Cfg F) (H : K.Ok), m ≤ #K.Q → ∃ d₀ : ℕ, ∀ (c : F[X]) (j d : ℕ), d₀ ≤ d → K.Var c j d →
      ((d + (K.R : F[X]).natDegree + 2 * c.natDegree : ℕ) : ℝ) ≤ d * (1 + η) →
      ∃ G : Finset F[X], c₉ * (qq F : ℝ) ^ d / log ((qq F : ℝ) ^ d) ^ 12 ≤ #G ∧
        ∀ g ∈ G, Member H c j d g := by
  obtain ⟨θ, c₉, η, hθ, hc₉, hη, hE⟩ := clean_fam F
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 / θ) one_lt_two
  refine ⟨m, c₉, η, hc₉, hη, fun K H hmQ => ?_⟩
  have hcard : Nat.card (D0 K.Q K.ε K.P) ≤ 4 := by
    refine (card_D0_le _ _ _).trans ?_
    have : #(primesOf K.P) ≤ 1 := card_le_one.2 fun a ha b hb => by
      have key : ∀ a ∈ primesOf K.P, a = K.P := fun a ha => by
        obtain ⟨i1, i2, i3⟩ := (Polynomial.mem_normalizedFactors_iff H.hP.2.ne_zero).1
          (Multiset.mem_toFinset.1 ha)
        exact eq_of_monic_of_associated i2 H.hP.2 (i1.associated_of_dvd H.hP.1 i3)
      rw [key a ha, key b hb]
    exact (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right this 1) : _ ≤ 2 ^ 2)
  have hle : (Nat.card (D0 K.Q K.ε K.P) : ℝ) / 2 ^ #K.Q ≤ θ := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hθ] at hm
    have h1 : (2 : ℝ) ^ m ≤ 2 ^ #K.Q := pow_le_pow_right₀ one_le_two hmQ
    have h2 : (Nat.card (D0 K.Q K.ε K.P) : ℝ) ≤ 4 := by exact_mod_cast hcard
    nlinarith
  have hM : ∀ p : F[X], Irreducible p → p ∣ H.det.W → p ∣ (K.R : F[X]) := fun p _ h => by
    refine h.trans ?_
    change (modQ K.Q : F[X]) ∣ (modQ K.T : F[X])
    rw [coe_modQ H.hQ, coe_modQ H.hT]
    exact prod_dvd_prod_of_subset _ _ _ fun v hv => mem_T_of_Q hv
  obtain ⟨X₀, hX₀⟩ := hE H.det _ K.R (by positivity) hle (quadDet_thin H.char H.hQ _) hM
  obtain ⟨d₀, hd₀⟩ := pow_unbounded_of_one_lt X₀ (show (1 : ℝ) < qq F by exact_mod_cast two_le_qq (F := F))
  refine ⟨d₀, fun c j d hd V hη' => ?_⟩
  obtain ⟨f₀, hG, hU⟩ := H.good V hη'
  obtain ⟨U, hsub, hcardU, hmem⟩ := hX₀ _ rfl
    (hd₀.le.trans (pow_le_pow_right₀ (by exact_mod_cast (by have := two_le_qq (F := F); omega : 1 ≤ qq F)) hd)) hG
  refine ⟨U.image (f₁ K.R f₀ d), by rwa [card_image_of_injective _ (f₁_inj _ _ _)], fun g hg => ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hg
  obtain ⟨a1, a2, a3, a4, a5⟩ := hU u (hsub hu)
  have := hmem u hu
  rw [a1, a2, a3, a4] at this
  exact a5 this.1 this.2

end Cfg

end

end Polys
