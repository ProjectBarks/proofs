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

public import FunctionFieldKernel.Mass.Clean

/-!
# The family of Proposition 19
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace MassSupply

open KernelCore SquareClasses IsDedekindDomain Polynomial
open scoped Classical

noncomputable section

section Gen

variable {K : Type} [Field K] [FFld K] [RatF K]

theorem gen_ne (v : Pl K) : gen v ≠ 0 := (isPl_gen v).2.ne_zero

theorem not_dvd_gen {v w : Pl K} (h : v ≠ w) : ¬ gen v ∣ gen w :=
  (isPl_gen v).not_dvd (isPl_gen w) (gen_inj.ne h)

theorem cop_gen {v : Pl K} {f : Pol K} (h : ¬ gen v ∣ f) : IsCoprime (gen v) f :=
  (isPl_gen v).1.coprime_iff_not_dvd.2 h

theorem ndvd_mul {v : Pl K} {f g : Pol K} (hf : ¬ gen v ∣ f) (hg : ¬ gen v ∣ g) :
    ¬ gen v ∣ f * g := fun h => ((isPl_gen v).1.prime.dvd_or_dvd h).elim hf hg

theorem ndvd_one (v : Pl K) : ¬ gen v ∣ (1 : Pol K) := fun h =>
  (isPl_gen v).1.not_isUnit (isUnit_of_dvd_one h)

/-- Chinese remaindering over places. -/
theorem crt (T : Finset (Pl K)) (m r : Pl K → Pol K)
    (hm : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → IsCoprime (m v) (m w)) :
    ∃ x : Pol K, ∀ v ∈ T, m v ∣ x - r v := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v T hv ih =>
    obtain ⟨x, hx⟩ := ih fun a ha b hb => hm a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb)
    have hc : IsCoprime (∏ w ∈ T, m w) (m v) := IsCoprime.prod_left fun w hw =>
      hm w (Finset.mem_insert_of_mem hw) v (Finset.mem_insert_self _ _) fun e => hv (e ▸ hw)
    obtain ⟨a, b, hab⟩ := hc
    refine ⟨x + a * (∏ w ∈ T, m w) * (r v - x), fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨-b * (r w - x), by linear_combination (r w - x) * hab⟩
    · obtain ⟨k, hk⟩ := hx w hw
      obtain ⟨l, hl⟩ : m w ∣ ∏ w ∈ T, m w := Finset.dvd_prod_of_mem m hw
      exact ⟨k + a * l * (r v - x), by rw [hl]; linear_combination hk⟩

theorem unitSq_pk {v : Pl K} {f : Pol K} (h : ¬ gen v ∣ f) (hs : Polys.ResSq (gen v) f) :
    KernelCore.UnitSq v (pk f) := by
  have h' : (ofPoly f : OInt K) ∉ v.asIdeal := (mem_iff_dvd v f).not.2 h
  exact unitSq_iff.2 ((sqAt_iff_unitSq v (coe_ne_zero' (ne_zero_of_notMem v h'))
    (ord_pk_zero v h)).1 ((sqAt_coe_iff v h').2 ((resSq_pk v f).2 hs)))

theorem squarefree_ofPoly {f : Pol K} (h : Squarefree f) : Squarefree (ofPoly f : OInt K) := by
  intro x hx
  obtain ⟨x, rfl⟩ : ∃ y : Pol K, ofPoly y = x := ⟨toPoly x, ofPoly_toPoly x⟩
  rw [← ofPoly_mul, ofPoly_dvd] at hx
  exact (h x hx).map (RatF.poly (k := K))

theorem ordInf_ratio {A c z : Pol K} (hA : A ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0) :
    ordInf (pk c ^ 2 * pk z / pk A) = A.natDegree - (2 * c.natDegree + z.natDegree) := by
  rw [← map_pow, ← map_mul, ordInf, map_div₀, vinf_pk (mul_ne_zero (pow_ne_zero _ hc) hz),
    vinf_pk hA, ← WithZero.exp_sub, WithZero.log_exp,
    natDegree_mul (pow_ne_zero _ hc) hz, natDegree_pow]
  push_cast; ring

theorem ord_ratio' {A c z : Pol K} (hA : A ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0) (v : Pl K) :
    ordv v (pk c ^ 2 * pk z / pk A) =
      2 * Polys.ord (gen v) c + Polys.ord (gen v) z - Polys.ord (gen v) A := by
  change ord v _ = _
  rw [← map_pow, ← map_mul, ord_div v (pk_ne.2 (mul_ne_zero (pow_ne_zero _ hc) hz)) (pk_ne.2 hA),
    ord_pk v (mul_ne_zero (pow_ne_zero _ hc) hz), ord_pk v hA,
    Polys.ord_mul _ (pow_ne_zero _ hc) hz, Polys.ord_pow]
  push_cast; ring

end Gen

variable {Z : Setup} (B : Fixed Z) (Qv : Finset (Pl Z.k))

/-- The places dividing `M`. -/
def pl (B : Fixed Z) (Qv : Finset (Pl Z.k)) : Finset (Pl Z.k) := B.T₀ ∪ Qv

/-- The modulus of the cell. -/
def modu : Polys.Mon (Fq Z.k) := md (pl B Qv) * md B.q₀

/-- The fixed factor of `c`. -/
def cfix : Polys.Mon (Fq Z.k) := ig (Ideal.span {B.δ.m₀}) * md ((B.T₀ ∪ Qv) \ Z.S)

theorem dvd_modu {v : Pl Z.k} : gen v ∣ (modu B Qv : Pol Z.k) ↔ v ∈ B.T₀ ∨ v ∈ Qv := by
  rw [modu, Submonoid.coe_mul, (isPl_gen v).1.prime.dvd_mul, dvd_md, dvd_md, pl,
    Finset.mem_union]
  exact ⟨fun h => h.elim id fun h => Or.inl (B.q₀_sub v h).1, Or.inl⟩

theorem goodModulus : B.GoodModulus Qv (ofPoly (modu B Qv : Pol Z.k)) := by
  refine ⟨by simpa using (modu B Qv).ne, fun v => (mem_iff_dvd v _).trans (dvd_modu B Qv), ?_⟩
  change _ ∣ idl _
  rw [← idl_md, ← idl_pow, idl_dvd, modu, Submonoid.coe_mul, pow_two]
  exact mul_dvd_mul_right (dvd_md_of fun v hv => dvd_md.2 (Finset.mem_union_left _
    (B.q₀_sub v hv).1)) _

variable {B Qv}

/-- The fixed data of the family. -/
structure Fix (B : Fixed Z) (Qv : Finset (Pl Z.k)) where
  p : Pl Z.k
  hS : Z.S = {p}
  hQ : ∀ v ∈ Qv, v ∉ B.T₀

namespace Fix

variable (G : Fix B Qv)

theorem mem_S {v : Pl Z.k} : v ∈ Z.S ↔ v = G.p := by rw [G.hS, Finset.mem_singleton]

theorem p_T : G.p ∈ B.T₀ := B.S_sub (G.mem_S.2 rfl)

theorem p_pl : G.p ∈ pl B Qv := Finset.mem_union_left _ G.p_T

theorem q_pl {v : Pl Z.k} (hv : v ∈ B.q₀) : v ∈ pl B Qv :=
  Finset.mem_union_left _ (B.q₀_sub v hv).1

theorem ne_p {v : Pl Z.k} (hv : v ∈ B.q₀) : v ≠ G.p := fun e => (B.q₀_sub v hv).2 (G.mem_S.2 e)

theorem Qv_pl (v : Pl Z.k) (hv : v ∈ Qv) : v ∈ pl B Qv ∧ v ≠ G.p ∧ v ∉ B.q₀ :=
  ⟨Finset.mem_union_right _ hv, fun e => G.hQ v hv (e ▸ G.p_T), fun h =>
    G.hQ v hv (B.q₀_sub v h).1⟩

theorem nA {v : Pl Z.k} (hv : v ≠ G.p) (j : ℕ) : ¬ gen v ∣ gen G.p ^ j :=
  (isPl_gen v).not_dvd_pow (not_dvd_gen hv) j

theorem ncfix : ¬ gen G.p ∣ (cfix B Qv : Pol Z.k) := by
  have h1 : ¬ gen G.p ∣ (ig (Ideal.span {B.δ.m₀}) : Pol Z.k) := fun h => by
    have h' := idl_dvd.2 h
    rw [idl_ig (span_ne B.δ.supp.1), idl_gen, Ideal.dvd_span_singleton] at h'
    exact (B.δ.E_spec G.p (B.δ.supp.2 G.p h')).1 (G.mem_S.2 rfl)
  have h2 : ¬ gen G.p ∣ (md ((B.T₀ ∪ Qv) \ Z.S) : Pol Z.k) := fun h =>
    (Finset.mem_sdiff.1 (dvd_md.1 h)).2 (G.mem_S.2 rfl)
  exact ndvd_mul h1 h2

/-- The coefficient `c` for a level. -/
def cof (_ : Fix B Qv) (l : Z.Lev) : Polys.Mon (Fq Z.k) := cfix B Qv * ig l.1

theorem deg_cof (l : Z.Lev) : (G.cof l).deg = (cfix B Qv).deg + (ig l.1).deg :=
  Polys.Mon.deg_mul _ _

theorem ncof (l : Z.Lev) : ¬ gen G.p ∣ (G.cof l : Pol Z.k) := by
  rw [cof, Submonoid.coe_mul]
  refine ndvd_mul G.ncfix fun h => l.2.2 G.p (G.mem_S.2 rfl) ?_
  rw [← Ideal.dvd_iff_le, ← idl_gen, ← idl_ig l.2.1]; exact idl_dvd.2 h

theorem cof_mem (l : Z.Lev) :
    (ofPoly (G.cof l : Pol Z.k) : OInt Z.k) ∈ Ideal.span {B.δ.m₀} * l.1 := by
  rw [← Ideal.dvd_span_singleton, ← idl, cof, Submonoid.coe_mul, idl_mul, idl_ig l.2.1]
  refine mul_dvd_mul_right ?_ _
  rw [cfix, Submonoid.coe_mul, idl_mul, idl_ig (span_ne B.δ.supp.1)]
  exact dvd_mul_right _ _

theorem dvd_cof (l : Z.Lev) {v : Pl Z.k} (hv : v ∈ pl B Qv) (hne : v ≠ G.p) :
    gen v ∣ (G.cof l : Pol Z.k) := by
  rw [cof, Submonoid.coe_mul, cfix, Submonoid.coe_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_md.2 (Finset.mem_sdiff.2 ⟨hv, mt G.mem_S.1 hne⟩)) _) _

theorem params (l : Z.Lev) (j : ℕ) :
    FamParams Z (ofPoly (gen G.p ^ j)) (ofPoly (G.cof l : Pol Z.k)) :=
  ⟨supp_iff.2 ⟨ofPoly_eq_zero.not.2 (pow_ne_zero _ (gen_ne G.p)), fun v hv h => G.nA (mt G.mem_S.2 hv) j
    ((mem_iff_dvd v _).1 h)⟩, by simpa using (G.cof l).ne, fun v hv h => by
      obtain rfl := G.mem_S.1 hv
      exact G.ncof l ((mem_iff_dvd _ _).1 h)⟩

/-- The local modulus at `v`. -/
def lm (_ : Fix B Qv) (v : Pl Z.k) : Pol Z.k := if v ∈ B.q₀ then gen v ^ 2 else gen v

/-- The prescribed residue of `z` at `v`. -/
def rs (j : ℕ) (v : Pl Z.k) : Pol Z.k :=
  if v = G.p then 1 else if v ∈ B.q₀ then gen v else gen G.p ^ j

theorem dvd_lm (v : Pl Z.k) : gen v ∣ G.lm v := by
  unfold lm; split_ifs
  exacts [dvd_pow_self _ two_ne_zero, dvd_rfl]

theorem lm_dvd {v : Pl Z.k} (hv : v ∈ pl B Qv) : G.lm v ∣ (modu B Qv : Pol Z.k) := by
  rw [modu, Submonoid.coe_mul, lm]
  split_ifs with h
  · rw [pow_two]; exact mul_dvd_mul (dvd_md.2 hv) (dvd_md.2 h)
  · exact dvd_mul_of_dvd_left (dvd_md.2 hv) _

theorem exists_res (j : ℕ) : ∃ f₀ : Pol Z.k, f₀.degree < (modu B Qv).deg ∧
    ∀ v ∈ pl B Qv, G.lm v ∣ f₀ - G.rs j v := by
  obtain ⟨x, hx⟩ := crt (pl B Qv) G.lm (G.rs j) fun v _ w _ hne => by
    have := cop_gen (not_dvd_gen hne)
    unfold lm; split_ifs
    exacts [this.pow, this.pow_left, this.pow_right, this]
  exact ⟨_, Polys.res_lt _ x, fun v hv => by
    convert dvd_add ((G.lm_dvd hv).trans (Polys.res_dvd _ x)) (hx v hv) using 1; ring⟩

/-- Properties of every element of the cell. -/
structure Mem (j i : ℕ) (c z : Pol Z.k) : Prop where
  mz : z.Monic
  mh : (Polys.f₂ (gen G.p ^ j) c z).Monic
  dh : (Polys.f₂ (gen G.p ^ j) c z).natDegree = i + j * (gen G.p).natDegree
  dz : z.natDegree + 2 * c.natDegree = i + j * (gen G.p).natDegree
  res : ∀ v ∈ pl B Qv, G.lm v ∣ z - G.rs j v

variable {G} {j i : ℕ} {c z : Pol Z.k}

theorem Mem.res' (H : G.Mem j i c z) {v : Pl Z.k} (hv : v ∈ pl B Qv) : gen v ∣ z - G.rs j v :=
  (G.dvd_lm v).trans (H.res v hv)

theorem Mem.resP (H : G.Mem j i c z) : gen G.p ∣ z - 1 := by
  simpa [rs] using H.res' G.p_pl

theorem Mem.nP (H : G.Mem j i c z) : ¬ gen G.p ∣ z := fun h =>
  ndvd_one _ ((dvd_iff_dvd_of_dvd_sub H.resP).1 h)

theorem Mem.resQ (H : G.Mem j i c z) {v : Pl Z.k} (hv : v ∈ B.q₀) : gen v ^ 2 ∣ z - gen v := by
  simpa [rs, lm, G.ne_p hv, hv] using H.res v (q_pl hv)

theorem Mem.ordQ (H : G.Mem j i c z) {v : Pl Z.k} (hv : v ∈ B.q₀) : Polys.ord (gen v) z = 1 := by
  have h2 := H.resQ hv
  have h1 : gen v ∣ z := (dvd_iff_dvd_of_dvd_sub ((dvd_pow_self _ two_ne_zero).trans h2)).2 dvd_rfl
  have h3 : ¬ gen v ^ 2 ∣ z := fun h => by
    have := (dvd_iff_dvd_of_dvd_sub h2).1 h
    rw [UnitDescent.pow_dvd_iff (isPl_gen v) (gen_ne v), Polys.ord_self (isPl_gen v)] at this
    omega
  have := UnitDescent.ord_pos_of (isPl_gen v) H.mz.ne_zero h1
  have := UnitDescent.ord_of_dvd_pow (isPl_gen v) H.mz.ne_zero h3
  omega

theorem Mem.resO (H : G.Mem j i c z) {v : Pl Z.k} (hv : v ∈ pl B Qv) (hne : v ≠ G.p)
    (hq : v ∉ B.q₀) : gen v ∣ z - gen G.p ^ j := by
  simpa [rs, hne, hq] using H.res' hv

theorem Mem.nO (H : G.Mem j i c z) {v : Pl Z.k} (hv : v ∈ pl B Qv) (hne : v ≠ G.p)
    (hq : v ∉ B.q₀) : ¬ gen v ∣ z := fun h =>
  G.nA hne j ((dvd_iff_dvd_of_dvd_sub (H.resO hv hne hq)).1 h)

/-- Hypotheses on `c` and `j`. -/
structure Var (G : Fix B Qv) (j : ℕ) (c : Pol Z.k) : Prop where
  pos : 1 ≤ j
  mc : c.Monic
  nc : ¬ gen G.p ∣ c
  dc : ∀ v ∈ pl B Qv, v ≠ G.p → gen v ∣ c

theorem var (G : Fix B Qv) (l : Z.Lev) (hj : 1 ≤ j) : G.Var j (G.cof l) :=
  ⟨hj, (G.cof l).monic, G.ncof l, fun _ => G.dvd_cof l⟩

theorem Mem.hP (H : G.Mem j i c z) (V : G.Var j c) :
    gen G.p ∣ Polys.f₂ (gen G.p ^ j) c z - c * c := by
  rw [show Polys.f₂ (gen G.p ^ j) c z - c * c = gen G.p ^ j + c ^ 2 * (z - 1) by rw [Polys.f₂]; ring]
  exact dvd_add (dvd_pow_self _ (by have := V.pos; omega)) (dvd_mul_of_dvd_right H.resP _)

theorem Mem.hO (_ : G.Mem j i c z) (V : G.Var j c) {v : Pl Z.k} (hv : v ∈ pl B Qv) (hne : v ≠ G.p) :
    gen v ∣ Polys.f₂ (gen G.p ^ j) c z - gen G.p ^ j := by
  rw [Polys.f₂, add_sub_cancel_left]
  exact dvd_mul_of_dvd_left ((V.dc v hv hne).trans (dvd_pow_self _ two_ne_zero)) _

theorem Mem.nh (H : G.Mem j i c z) (V : G.Var j c) {v : Pl Z.k} (hv : v ∈ pl B Qv) :
    ¬ gen v ∣ Polys.f₂ (gen G.p ^ j) c z := fun h => by
  by_cases e : v = G.p
  · subst e; exact ndvd_mul V.nc V.nc ((dvd_iff_dvd_of_dvd_sub (H.hP V)).1 h)
  · exact G.nA e j ((dvd_iff_dvd_of_dvd_sub (H.hO V hv e)).1 h)

theorem Mem.sqP (H : G.Mem j i c z) (V : G.Var j c) :
    KernelCore.UnitSq G.p (pk (z * Polys.f₂ (gen G.p ^ j) c z)) :=
  unitSq_pk (ndvd_mul H.nP (H.nh V G.p_pl)) ⟨c, by
    convert dvd_neg.2 (dvd_add (dvd_mul_of_dvd_left H.resP (Polys.f₂ (gen G.p ^ j) c z))
      (H.hP V)) using 1; ring⟩

theorem Mem.sqQ (H : G.Mem j i c z) (V : G.Var j c) {v : Pl Z.k} (hv : v ∈ Qv) :
    KernelCore.UnitSq v (pk (z * Polys.f₂ (gen G.p ^ j) c z)) := by
  obtain ⟨h1, h2, h3⟩ := G.Qv_pl v hv
  exact unitSq_pk (ndvd_mul (H.nO h1 h2 h3) (H.nh V h1)) ⟨gen G.p ^ j, by
    convert dvd_neg.2 (dvd_add (dvd_mul_of_dvd_left (H.resO h1 h2 h3)
      (Polys.f₂ (gen G.p ^ j) c z)) (dvd_mul_of_dvd_right (H.hO V h1 h2) (gen G.p ^ j))) using 1
    ring⟩

theorem famH_eq (A c z : Pol Z.k) : famH (ofPoly A) (ofPoly c) (ofPoly z) =
    (ofPoly (Polys.f₂ A c z) : OInt Z.k) := by rw [famH, Polys.f₂, ofPoly_add, ofPoly_mul, ofPoly_pow]

theorem radF_eq (A c z : Pol Z.k) : radF (ofPoly A) (ofPoly c) (ofPoly z) =
    (ofPoly (z * Polys.f₂ A c z) : OInt Z.k) := by rw [radF, famH_eq, ofPoly_mul]

theorem Mem.F0 (H : G.Mem j i c z) : z * Polys.f₂ (gen G.p ^ j) c z ≠ 0 :=
  mul_ne_zero H.mz.ne_zero H.mh.ne_zero

theorem Mem.clsz (H : G.Mem j i c z) :
    B.cls (ofPoly z) = idl (Polys.part (md B.T₀) z) := by
  rw [cls_eq B (by simpa using H.mz.ne_zero)]
  exact out_eq_part H.mz.ne_zero (fun _ => dvd_md.2) fun _ h h' => absurd (dvd_md.1 h) h'

theorem Mem.clsh (H : G.Mem j i c z) (V : G.Var j c) :
    B.cls (ofPoly (Polys.f₂ (gen G.p ^ j) c z)) = idl (Polys.f₂ (gen G.p ^ j) c z) := by
  rw [cls_eq B (by simpa using H.mh.ne_zero)]
  exact (primeTo_iff.1 ((primeTo_idl H.mh.ne_zero).2 fun v hv =>
    H.nh V (Finset.mem_union_left _ hv))).outI_eq

theorem Mem.shape (H : G.Mem j i c z) {f : Pol Z.k} (hf : f ≠ 0)
    (e : ∀ v ∈ B.T₀, Polys.ord (gen v) f = Polys.ord (gen v) z) :
    idl f = prodV B.q₀ * out B.T₀ (ofPoly f) := by
  rw [prodV_eq]
  refine eq_of_ex (idl_ne hf) (mul_ne_zero (rad_ne _) (out_ne _ _)) fun v => ?_
  rw [ex_mul v (rad_ne _) (out_ne _ _), ex_rad, out]
  by_cases hv : v ∈ B.T₀
  · rw [ex_outI_of_mem _ hv, ex_idl v hf, e v hv]
    split_ifs with hq
    · exact H.ordQ hq
    · rw [add_zero]
      refine Polys.ord_eq_zero H.mz.ne_zero ?_
      by_cases ep : v = G.p
      · exact ep ▸ H.nP
      · exact H.nO (Finset.mem_union_left _ hv) ep hq
  · rw [ex_outI_of_notMem _ hv (span_ne (by simpa using hf)),
      ite_eq_right fun h => hv (B.q₀_sub v h).1, zero_add]; rfl

theorem Mem.shaped (H : G.Mem j i c z) (V : G.Var j c) :
    B.Shaped (ofPoly (gen G.p ^ j)) (ofPoly c) (ofPoly z) := by
  have hz : (ofPoly z : OInt Z.k) ≠ 0 := by simpa using H.mz.ne_zero
  refine ⟨hz, ?_, ?_⟩
  · rw [cls_eq B hz]; exact H.shape H.mz.ne_zero fun _ _ => rfl
  · rw [famH_eq]
    exact (primeTo_idl H.mh.ne_zero).2 fun v hv => H.nh V (Finset.mem_union_left _ hv)

theorem Mem.splits (H : G.Mem j i c z) (V : G.Var j c) :
    FamSplits Qv (ofPoly (gen G.p ^ j)) (ofPoly c) (ofPoly z) := fun v hv =>
  ⟨(mem_iff_dvd v c).2 (V.dc v (G.Qv_pl v hv).1 (G.Qv_pl v hv).2.1), by
    rw [radF_eq]; exact H.sqQ V hv⟩

theorem Mem.dF (H : G.Mem j i c z) : (z * Polys.f₂ (gen G.p ^ j) c z).natDegree + 2 * c.natDegree =
    2 * (i + j * (gen G.p).natDegree) := by
  rw [natDegree_mul H.mz.ne_zero H.mh.ne_zero, H.dh]; have := H.dz; omega

theorem Mem.inf (H : G.Mem j i c z) : InfSq (pk (z * Polys.f₂ (gen G.p ^ j) c z)) :=
  infSq_of H.F0 ⟨i + j * (gen G.p).natDegree - c.natDegree, by have := H.dF; omega⟩
    ⟨1, by rw [(H.mz.mul H.mh).leadingCoeff, mul_one]⟩

theorem Mem.sqf (H : G.Mem j i c z) (V : G.Var j c)
    (hs : Squarefree (B.cls (radF (ofPoly (gen G.p ^ j)) (ofPoly c) (ofPoly z)))) :
    Squarefree (z * Polys.f₂ (gen G.p ^ j) c z) := by
  rw [radF_eq, cls_eq B (by simpa using H.F0)] at hs
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero H.F0]
  intro x hx hd
  obtain ⟨v, hv⟩ := exists_pl hx
  have hd' : gen v ^ 2 ∣ z * Polys.f₂ (gen G.p ^ j) c z := by
    rw [pow_two]; exact (hv.mul_mul hv).dvd.trans hd
  have h2 := (UnitDescent.pow_dvd_iff (isPl_gen v) H.F0 2).1 hd'
  by_cases hT : v ∈ B.T₀
  · rw [Polys.ord_mul _ H.mz.ne_zero H.mh.ne_zero,
      Polys.ord_eq_zero H.mh.ne_zero (H.nh V (Finset.mem_union_left _ hT))] at h2
    by_cases hq : v ∈ B.q₀
    · rw [H.ordQ hq] at h2; omega
    by_cases ep : v = G.p
    · subst ep; rw [Polys.ord_eq_zero H.mz.ne_zero H.nP] at h2; omega
    · rw [Polys.ord_eq_zero H.mz.ne_zero (H.nO (Finset.mem_union_left _ hT) ep hq)] at h2; omega
  · refine v.prime.not_isUnit (hs _ ((dvd_iff_ex (mul_ne_zero v.ne_bot v.ne_bot)
      (out_ne _ _)).2 fun w => ?_))
    rw [ex_mul w v.ne_bot v.ne_bot, ex_pl]
    split_ifs with e
    · subst e
      rw [out, ex_outI_of_notMem _ hT (span_ne (by simpa using H.F0)), ← idl, ex_idl v H.F0]
      exact h2
    · exact Nat.zero_le _

/-- The cell. -/
theorem exists_cell (V : G.Var j c) {n : ℕ} (hi : 1 ≤ i)
    (hn : n + (modu B Qv).deg + 2 * c.natDegree = i + j * (gen G.p).natDegree) :
    ∃ z₀ : Pol Z.k, ∀ u : Pol Z.k, u.degree < n → G.Mem j i c (z₀ + modu B Qv * u) := by
  obtain ⟨f₀, h₀, hr⟩ := G.exists_res j
  refine ⟨f₀ + (modu B Qv : Pol Z.k) * X ^ n, fun u hu => ?_⟩
  rw [show f₀ + (modu B Qv : Pol Z.k) * X ^ n + (modu B Qv : Pol Z.k) * u = Polys.f₁ (modu B Qv) f₀ n u by rw [Polys.f₁]; ring]
  obtain ⟨m1, d1⟩ := Polys.f₁_spec h₀ hu
  obtain ⟨m2, d2⟩ := Polys.f₂_spec (A := gen G.p ^ j) V.mc m1 (by rw [natDegree_pow, d1]; omega)
  exact ⟨m1, m2, by omega, by omega, fun v hv => by
    rw [show Polys.f₁ (modu B Qv) f₀ n u - G.rs j v = (modu B Qv : Pol Z.k) * (X ^ n + u) +
      (f₀ - G.rs j v) by rw [Polys.f₁]; ring]
    exact dvd_add (dvd_mul_of_dvd_left (G.lm_dvd hv) _) (hr v hv)⟩

end Fix

end

end MassSupply
