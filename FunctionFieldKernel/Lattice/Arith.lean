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

public import FunctionFieldKernel.StrongApprox.Torus
public import FunctionFieldKernel.Algebra.Api
public import FunctionFieldKernel.Defs.InfNorm

/-!
# Arithmetic at one finite place and reduction in the `S`-order

`SI v c` says that `c` is integral at every finite place other than `v`. Elements of the
`S`-order whose norms lie in a fixed finite set fall into finitely many cosets of the
norm-one group.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace LatticeAction

open KernelCore IsDedekindDomain
open StrongApproximation (pg span_pg pg_ne mem_iff_pg pg_mem pg_notMem finite_pdeg_le)
open KernelCore.Algebra (Q coord ofCoord coord_ofCoord coord_smul ext_coord qinv mul_qinv qinv_mul
  nrd_qinv nrd_smul gsmul InR inR_map smul_mem_scale mem_scale span_smul_eq exists_rep idx
  idx_ismul inOS_star isOrder_iff inOS_integral star_smul' expo_eq_zero_iff le_expo_iff)

variable {k : Type} [Field k] [FFld k] [RatF k]

/-- The image of an integer in `k`. -/
abbrev up (x : OInt k) : k := algebraMap (OInt k) k x

theorem up_ne {x : OInt k} (hx : x ≠ 0) : up x ≠ 0 := OInt.coe_ne_zero_iff.2 hx

/-! ### The generator of `v` -/

theorem ordv_coe (v : Place k) {x : OInt k} (hx : x ≠ 0) :
    ordv v (up x) = expo v (Ideal.span {x}) := by
  have hs : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hx
  rw [ordv, up, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    WithZero.log_exp, neg_neg, expo, v.count_normalizedFactors_eq_multiplicity hs]

theorem ordv_pg (v : Place k) : ordv v (up (pg v)) = 1 := by
  rw [ordv_coe v (pg_ne v), span_pg, KernelCore.Algebra.expo_self]; rfl

theorem pow_pg_dvd {v : Place k} {x : OInt k} {n : ℕ} :
    pg v ^ n ∣ x ↔ x ∈ v.asIdeal ^ n := by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, span_pg]

theorem pg_not_unit (v : Place k) : ¬ IsUnit (pg v) := fun h =>
  v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (pg_mem v) h)

theorem exists_split (v : Place k) {x : OInt k} (hx : x ≠ 0) :
    ∃ (e : ℕ) (y : OInt k), x = pg v ^ e * y ∧ y ∉ v.asIdeal := by
  obtain ⟨y, hy, hd⟩ := (FiniteMultiplicity.of_not_isUnit (pg_not_unit v) hx).exists_eq_pow_mul_and_not_dvd
  exact ⟨_, y, hy, fun h => hd ((mem_iff_pg v y).1 h)⟩

theorem supp_pg {W : Set (Place k)} {v : Place k} (hv : v ∈ W) (n : ℕ) : Supp W (pg v ^ n) :=
  ⟨pow_ne_zero _ (pg_ne v), fun w hw => by
    by_contra h
    exact pg_notMem (v := v) (fun (e : w = v) => h (e ▸ hv)) (w.isPrime.mem_of_pow_mem n hw)⟩

theorem pdeg_pow (x : OInt k) (n : ℕ) : pdeg (x ^ n) = n * pdeg x := by
  simp [pdeg, toPoly]

theorem pdeg_mul {x y : OInt k} (hx : x ≠ 0) (hy : y ≠ 0) : pdeg (x * y) = pdeg x + pdeg y := by
  have hx' : toPoly x ≠ 0 := mt toPoly_eq_zero.1 hx
  have hy' : toPoly y ≠ 0 := mt toPoly_eq_zero.1 hy
  rw [pdeg, pdeg, pdeg, ← Polynomial.natDegree_mul hx' hy']; simp [toPoly]

theorem absNorm_span {x : OInt k} (hx : x ≠ 0) :
    Ideal.absNorm (Ideal.span {x}) = qcard k ^ pdeg x := by
  have hf : toPoly x ≠ 0 := mt toPoly_eq_zero.1 hx
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have e : Ideal.span {x} = (Ideal.span {toPoly x}).map ((RatF.poly (k := k)) :
      Polynomial (Fq k) →+* OInt k) := by
    rw [Ideal.map_span, Set.image_singleton]; exact congrArg (fun y => Ideal.span {y})
      (ofPoly_toPoly x).symm
  rw [Nat.card_congr (Ideal.quotientEquiv _ _ (RatF.poly (k := k)) e).symm.toEquiv]
  change Nat.card (AdjoinRoot (toPoly x)) = _
  have : Module.Finite (Fq k) (AdjoinRoot (toPoly x)) := (AdjoinRoot.powerBasis hf).finite
  rw [Module.natCard_eq_pow_finrank (K := Fq k), (AdjoinRoot.powerBasis hf).finrank]; rfl

theorem resCard_eq (v : Place k) : resCard v = qcard k ^ pdeg (pg v) := by
  rw [resCard, ← span_pg, absNorm_span (pg_ne v)]

theorem ordv_le_pdeg (v : Place k) (hd : 0 < pdeg (pg v)) {x : OInt k} (hx : x ≠ 0) :
    ordv v (up x) ≤ pdeg x := by
  have hs : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hx
  obtain ⟨y, hy⟩ := (pow_pg_dvd (v := v) (n := expo v (Ideal.span {x}))).2
    (KernelCore.Algebra.le_pow_expo v _ (Ideal.mem_span_singleton_self x))
  rw [ordv_coe v hx]
  generalize expo v (Ideal.span {x}) = e at hy
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; exact hx hy
  rw [hy, pdeg_mul (pow_ne_zero _ (pg_ne v)) hy0, pdeg_pow]
  have := Nat.le_mul_of_pos_right e hd
  omega

/-! ### Elements integral outside `v` -/

/-- `c` is integral at every finite place other than `v`. -/
def SI (v : Place k) (c : k) : Prop := ∀ w : Place k, w ≠ v → w.valuation k c ≤ 1

theorem si_up (v : Place k) (x : OInt k) : SI v (up x) := fun w _ => w.valuation_le_one x

theorem SI.mul {v : Place k} {c d : k} (hc : SI v c) (hd : SI v d) : SI v (c * d) := fun w hw => by
  rw [map_mul]; exact mul_le_one' (hc w hw) (hd w hw)

theorem val_supp {W : Set (Place k)} {s : OInt k} (hs : Supp W s) {w : Place k} (hw : w ∉ W) :
    w.valuation k (up s) = 1 :=
  (w.valuation_eq_one_iff_notMem (K := k)).2 fun h => hw (hs.2 w h)

theorem si_of_supp {W : Set (Place k)} {v : Place k} (hW : ∀ w ∈ W, w = v) {s : OInt k}
    (hs : Supp W s) {c : k} (h : SI v (up s * c)) : SI v c := fun w hw => by
  have := h w hw
  rwa [map_mul, val_supp hs fun h => hw (hW w h), one_mul] at this

theorem exists_up {v : Place k} {c : k} (hc : SI v c) (h : v.valuation k c ≤ 1) :
    ∃ x : OInt k, up x = c :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one k c fun w => by
    by_cases hw : w = v
    · exact hw ▸ h
    · exact hc w hw

/-! ### The `S`-order -/

variable {a b : k} {O : Submodule (OInt k) (Q k a b)} {W : Set (Place k)}

theorem inOS_of_mem {x : Q k a b} (hx : x ∈ O) : InOS O W x := ⟨1, supp_one, by rwa [one_smul]⟩

theorem inOS_up_smul (t : OInt k) {x : Q k a b} (hx : InOS O W x) : InOS O W (up t • x) :=
  let ⟨s, hs, h⟩ := hx; ⟨s, hs, by rw [← gsmul, smul_comm]; exact O.smul_mem t h⟩

theorem inOS_of_supp {t : OInt k} (ht : Supp W t) {x : Q k a b} (hx : InOS O W (up t • x)) :
    InOS O W x :=
  let ⟨s, hs, h⟩ := hx; ⟨s * t, hs.mul ht, by rw [mul_smul, gsmul t]; exact h⟩

theorem inOS_add {x y : Q k a b} (hx : InOS O W x) (hy : InOS O W y) : InOS O W (x + y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  refine ⟨s * t, hs.mul ht, ?_⟩
  rw [smul_add]
  exact add_mem (by rw [mul_comm, mul_smul]; exact O.smul_mem t hx)
    (by rw [mul_smul]; exact O.smul_mem s hy)

/-- A fixed integer relating `O` and the standard lattice. -/
theorem exists_sandwich (hO : IsOrder O) : ∃ r : OInt k, r ≠ 0 ∧
    (∀ x : Q k a b, (∀ j, InR (OInt k) (coord x j)) → up r • x ∈ O) ∧
    ∀ x ∈ O, ∀ j, InR (OInt k) (up r * coord x j) := by
  obtain ⟨r, hr, h1, h2⟩ := (isOrder_iff.1 hO).toIsLat.sandwich
  exact ⟨r, OInt.coe_ne_zero_iff.1 hr, fun x hx => h1 (smul_mem_scale _ hx),
    fun x hx j => coord_smul (up r) x j ▸ h2 (smul_mem_scale _ hx) j⟩

/-! ### Reduction -/

/-- A common multiple, up to powers of `pg v`, of finitely many integers. -/
theorem exists_modulus {v : Place k} (hv : v ∈ W) (N : Finset (OInt k))
    (hN : ∀ ν ∈ N, ν ≠ 0) : ∃ M : OInt k, M ∉ v.asIdeal ∧
      ∀ ν ∈ N, ∃ s t : OInt k, Supp W s ∧ s * M = ν * t := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨1, KernelCore.Algebra.one_notMem v, by simp⟩
  | insert ν N _ ih =>
    obtain ⟨M, hM, h⟩ := ih fun μ hμ => hN μ (Finset.mem_insert_of_mem hμ)
    obtain ⟨e, y, rfl, hy⟩ := exists_split v (hN ν (Finset.mem_insert_self _ _))
    refine ⟨y * M, KernelCore.Algebra.notMem_mul hy hM, fun μ hμ => ?_⟩
    rcases Finset.mem_insert.1 hμ with rfl | hμ
    · exact ⟨_, M, supp_pg hv e, by ring⟩
    · obtain ⟨s, t, hs, e'⟩ := h μ hμ
      exact ⟨s, y * t, hs, by rw [mul_left_comm, e']; ring⟩

/-- **Reduction.** Elements of the `S`-order with norm in a fixed finite set of integers lie
in finitely many cosets `Γ r`. -/
theorem reduce (hO : IsOrder O) {v : Place k} (hv : v ∈ W) (hW : ∀ w ∈ W, w = v)
    (N : Finset (OInt k)) (hN : ∀ ν ∈ N, ν ≠ 0) :
    ∃ C : Finset (Q k a b)ˣ, ∀ u : (Q k a b)ˣ, InOS O W (u : Q k a b) →
      (∃ ν ∈ N, up ν = nrd (u : Q k a b)) →
      ∃ r ∈ C, ∃ g ∈ gammaW hO W, (u : Q k a b) = g.val * r := by
  classical
  obtain ⟨M, hM, hMN⟩ := exists_modulus hv N hN
  have hM0 : M ≠ 0 := fun e => hM (e ▸ zero_mem _)
  have hI : Ideal.span {M} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hM0
  let l : Level W := ⟨Ideal.span {M}, hI, fun w hw h =>
    hM (hW w hw ▸ h (Ideal.mem_span_singleton_self M))⟩
  have hidx : idx (l.1 • O) O ≠ 0 := by
    rw [idx_ismul (isOrder_iff.1 hO).toIsLat hI]
    exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.1 hI)
  let L := O.toAddSubgroup
  let L' := ((l.1 • O).toAddSubgroup).addSubgroupOf L
  haveI : Finite (L ⧸ L') := Nat.finite_of_card_ne_zero hidx
  let rp : Q k a b → L := fun x =>
    if h : InOS O W x then ⟨(exists_rep l h).choose, (exists_rep l h).choose_spec.1⟩ else 0
  have hrp : ∀ x, InOS O W x → InIOS O W l.1 (x - rp x) := fun x h => by
    simp only [rp, dite_eq_left h]; exact (exists_rep l h).choose_spec.2
  let P : (Q k a b)ˣ → Prop := fun u =>
    InOS O W (u : Q k a b) ∧ ∃ ν ∈ N, up ν = nrd (u : Q k a b)
  let key : {u // P u} → N × (L ⧸ L') := fun u =>
    (⟨u.2.2.choose, u.2.2.choose_spec.1⟩, (rp u.1 : L ⧸ L'))
  obtain ⟨C, hC⟩ := KernelCore.Approx.finite_cover_of (fun _ : {u // P u} => True)
    (fun r u => ∃ g ∈ gammaW hO W, ((u.1 : (Q k a b)ˣ) : Q k a b) = g.val * r.1) key
    fun r u _ _ e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have hrn : up r.2.2.choose = nrd (r.1 : Q k a b) := r.2.2.choose_spec.2
      have hun : up u.2.2.choose = nrd (u.1 : Q k a b) := u.2.2.choose_spec.2
      have hν := r.2.2.choose_spec.1
      have e1' : r.2.2.choose = u.2.2.choose := congrArg Subtype.val e1
      rw [← e1'] at hun
      generalize r.2.2.choose = ν at hrn hun hν
      have hr := r.2.1
      have hu := u.2.1
      generalize (r.1 : Q k a b) = x at hr hrn e2 ⊢
      generalize (u.1 : Q k a b) = y at hu hun e2 ⊢
      have hd : ((rp y : L) : Q k a b) - rp x ∈ l.1 • O := by
        have := QuotientAddGroup.eq.1 e2
        rw [AddSubgroup.mem_addSubgroupOf] at this
        rw [sub_eq_neg_add]; exact this
      have hd' : InIOS O W l.1 (y - x) := by
        have h0 : InIOS O W l.1 (((rp y : L) : Q k a b) - rp x) :=
          ⟨1, supp_one, by rwa [one_smul]⟩
        have := ((hrp y hu).add h0).add (hrp x hr).neg
        rwa [show y - rp y + ((rp y : Q k a b) - rp x) + -(x - rp x) = y - x by abel] at this
      obtain ⟨s, hs, hz⟩ := hd'
      obtain ⟨s', t, hs', est⟩ := hMN ν hν
      change s • (y - x) ∈ Ideal.span {M} • O at hz
      rw [span_smul_eq] at hz
      obtain ⟨w, hw, hzw⟩ := mem_scale.1 hz
      have hν0 : up ν ≠ 0 := up_ne (hN ν hν)
      have hx0 : nrd x ≠ 0 := hrn ▸ hν0
      have hmem : InOS O W (y * qinv x) := by
        have e3 : y * qinv x = 1 + (up ν)⁻¹ • ((y - x) * star x) := by
          rw [← mul_qinv hx0, qinv, hrn, sub_mul, mul_smul_comm, mul_smul_comm, smul_sub,
            add_sub_cancel]
        rw [e3]
        refine inOS_add (inOS_of_mem hO.one_mem) (inOS_of_supp (hs'.mul hs) ?_)
        have e5 : up s' * up M = up ν * up t := by
          rw [up, up, up, up, ← map_mul, ← map_mul, est]
        have e4 : up (s' * s) • (up ν)⁻¹ • ((y - x) * star x) = up t • (w * star x) := by
          rw [← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, smul_smul]
          congr 1
          rw [gsmul] at hzw
          have : up (s' * s) * (up ν)⁻¹ = (up s' * (up ν)⁻¹) * up s := by
            rw [up, map_mul]; ring
          rw [this, mul_smul, ← hzw, smul_smul]
          congr 1
          field_simp
          linear_combination e5
        rw [e4]
        exact inOS_up_smul t ((inOS_of_mem hw).mul hO (inOS_star hO hr))
      have hn1 : nrd (y * qinv x) = 1 := by
        rw [nrd_mul, nrd_qinv, ← hrn, ← hun, mul_inv_cancel₀ hν0]
      refine ⟨⟨_, hn1⟩, ⟨hmem, inOS_star hO hmem⟩, ?_⟩
      change y = y * qinv x * x
      rw [mul_assoc, qinv_mul hx0, mul_one]
  exact ⟨C.image Subtype.val, fun u hu hn =>
    let ⟨r, hr, h⟩ := hC ⟨u, hu, hn⟩ trivial; ⟨r.1, Finset.mem_image_of_mem _ hr, h⟩⟩

end LatticeAction

end
