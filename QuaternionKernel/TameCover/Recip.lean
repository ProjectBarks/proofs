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

public import QuaternionKernel.TameCover.Choice
public import QuaternionKernel.TameCover.AuxSink

/-!
# Uniqueness of the product formula on a quadratic torus

Prasad–Rapinchuk 1996, Appendix B. From `KummerPair` in `k(√d, ζ_q)` we obtain `s ∈ k(√d)`
such that `s` is a unit and no `q`-th power at one place above `v₁`, a unit `q`-th power
at the other, and pairs to zero with `x / x̄` at every other counted place. Hence only the
term at `v₁` survives.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace TameCover

open NumberField IsDedekindDomain
open QuaternionKernel.Local
open QuaternionKernel (Kv Place ordv OrdGe resCard LocSq)
open QuaternionKernel.Squares (IntAt up intAt_one intAt_zero QE toQ scE cjE rtE quoE nm)
open Inputs

variable {k : Type} [Field k] [NumberField k] {d : k} [Fact (¬ IsSquare d)]

/-- `1 + t √d`. -/
def xt (t : k) : QE d := ofC (1, t)

theorem crd_xt (t : k) : crd (xt t : QE d) = (1, t) := rfl

theorem xt_ne_zero (t : k) : (xt t : QE d) ≠ 0 := fun h => by
  have : (crd (xt t : QE d)).1 = (crd (0 : QE d)).1 := by rw [h]
  simp [crd_xt, show (crd (0 : QE d)).1 = 0 from rfl] at this

theorem homE_xt {M : Type} [Field M] {f : k →+* M} {s : M} (hs : s * s = f d) (t : k) :
    homE f s hs (quoE (xt t)) = (1 + f t * s) / (1 - f t * s) := by
  rw [homE_quoE hs (xt_ne_zero t), homE_apply, homE_cj, crd_xt]; simp

theorem homV_xt {v : Place k} (h : LocSq v d) (t : k) :
    homV h (quoE (xt t)) = ratio (rootAt v d) (emb v t) := homE_xt _ t

theorem rootAt_ne_zero {v : Place k} (h : LocSq v d) : rootAt v d ≠ 0 := fun e => by
  have := rootAt_mul h
  rw [e, mul_zero, eq_comm, map_eq_zero] at this
  exact QuaternionKernel.Squares.F_ne_zero this

theorem qnear_xt {v : Place k} {n : ℕ} {t : k} (h : Sm n (emb v t)) : QNear v n (1, t) :=
  ⟨ordGe_iff.2 (by simp), ordGe_iff.2 h⟩

open Classical in
/-- Choose `t` with ratio a uniformizer on `U` and small on `Z`; `t` may be shifted by
multiples of `N`. -/
theorem exists_t (U Z : Finset (Place k)) (hU : ∀ v ∈ U, LocSq v d) (hUZ : ∀ v ∈ U, v ∉ Z)
    (n : ℕ) : ∃ (t : k) (N : ℕ), 0 < N ∧ ∀ R : ℕ,
      (∀ v (hv : v ∈ U), ord (homV (hU v hv) (quoE (xt (t + ((N * R : ℕ) : k))))) = 1) ∧
      ∀ v ∈ Z, Sm n (emb v (t + ((N * R : ℕ) : k))) ∧ ∀ h : LocSq v d,
        Sm 1 (homV h (quoE (xt (t + ((N * R : ℕ) : k)))) - 1) := by
  have key : ∀ v : Place k, ∃ (x : Kv v) (m : ℤ),
      (v ∈ U → ∀ t, Sm m (t - x) → ord (ratio (rootAt v d) t) = 1) ∧
      (v ∉ U → ∀ t, Sm m (t - x) → Sm n t ∧
        (LocSq v d → Sm 1 (ratio (rootAt v d) t - 1))) := fun v => by
    by_cases hv : v ∈ U
    · obtain ⟨x, m, h⟩ := exists_ratio_unif (rootAt_ne_zero (hU v hv))
      exact ⟨x, m, fun _ t ht => (h t ht).2, fun h' => absurd hv h'⟩
    · refine ⟨0, max (n : ℤ) (1 - ord (rootAt v d)), fun h' => absurd h' hv, fun _ t ht => ?_⟩
      rw [sub_zero] at ht
      exact ⟨ht.mono (le_max_left _ _), fun h =>
        (ratio_deep (rootAt_ne_zero h) (ht.mono (le_max_right _ _))).2⟩
  choose x m hx using key
  obtain ⟨t, ht⟩ := weakApprox (U ∪ Z) x m
  obtain ⟨N, hN, hNm⟩ := exists_shift (U ∪ Z) m
  have near : ∀ v ∈ U ∪ Z, ∀ R : ℕ, Sm (m v) (emb v (t + ((N * R : ℕ) : k)) - x v) :=
    fun v hv R => by
      rw [map_add, add_sub_right_comm]; exact (ht v hv).add (hNm v hv R)
  refine ⟨t, N, hN, fun R => ⟨fun v hv => ?_, fun v hv => ?_⟩⟩
  · rw [homV_xt]; exact (hx v).1 hv _ (near v (Finset.mem_union_left _ hv) R)
  · have := (hx v).2 (fun h => hUZ v h hv) _ (near v (Finset.mem_union_right _ hv) R)
    exact ⟨this.1, fun h => by rw [homV_xt]; exact this.2 h⟩

/-! ### Terms and supports -/

/-- Places where `x` may fail to be a unit. -/
def supp (d : k) (x : k × k) : Finset (Place k) :=
  ((QuaternionKernel.Squares.finite_ord_ne_zero x.1).union ((QuaternionKernel.Squares.finite_ord_ne_zero x.2).union
    (QuaternionKernel.Squares.finite_ord_ne_zero (qnrd d x)))).toFinset

theorem qunit_of_notMem {v : Place k} {x : k × k} (hx : qnrd d x ≠ 0) (h : v ∉ supp d x) :
    QUnit v d x := by
  simp only [supp, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
    not_not] at h
  have key : ∀ y : k, QuaternionKernel.Squares.ord v y = 0 → OrdGe v 0 y := fun y hy =>
    ordGe_iff.2 (intAt_iff_sm.1 (QuaternionKernel.Squares.intAt_of_nonneg v hy.ge))
  exact ⟨key _ h.1, key _ h.2.1, (QuaternionKernel.Squares.ord_eq_zero_iff v hx).1 h.2.2⟩

theorem term_crd {q : ℕ} {v : Place k} (h : LocSq v d) (c : Kv v → Kv v → ZMod q)
    {x s : QE d} (hx : x ≠ 0) (hs : s ≠ 0) :
    term v d c (crd x) (crd (quoE s)) = c (homV h (quoE x)) (homV h s / homV h (cjE s)) := by
  rw [term, ite_eq_left h, ← crd_cj, evAt_crd h, evAt_crd h, evAt_crd h,
    show homV h (quoE x) = _ from homE_quoE _ hx, show homV h (quoE s) = _ from homE_quoE _ hs]
  rfl

theorem map_ne {M : Type} [Field M] (f : QE d →+* M) {x : QE d} (hx : x ≠ 0) : f x ≠ 0 :=
  (map_ne_zero f).2 hx

/-- Orthogonal pairs have vanishing symbol. -/
theorem Orth.eq_zero {q : ℕ} {v : Place k} {c : Kv v → Kv v → ZMod q} (C : TameSym v c)
    (hg : Good q v) (hq : q ≠ 0) {x y : Kv v} (hx : x ≠ 0) (hy : y ≠ 0) (h : Orth q x y) :
    c x y = 0 := by
  rcases h with ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨⟨m, hm⟩, ⟨l, hl⟩⟩
  · rw [C.skew y x hy hx, TS.of_pow C (rc_good hg) hq hy hx hz, neg_zero]
  · exact TS.of_pow C (rc_good hg) hq hx hy hz
  · have := (TS.tame C).formula (rc_good hg) (Units.mk0 x hx) (Units.mk0 y hy)
    change c x y = (ord x : ZMod q) * (ord y : ZMod q) * _ + (ord x : ZMod q) * _ -
      (ord y : ZMod q) * _ at this
    rw [this, hm, hl]; simp

/-! ### The second place -/

section Main

variable {F : Type} [Field F] [NumberField F] [_root_.Algebra (QE d) F] [IsGalois (QE d) F]
  {q : ℕ} [NeZero q] [IsCyclotomicExtension {q} (QE d) F]

omit [IsGalois (QE d) F] in
theorem not_dvd_one (hq : q.Prime) : ¬ (q : ℤ) ∣ 1 := fun h =>
  hq.not_dvd_one (by exact_mod_cast h)

omit [IsGalois (QE d) F] in
/-- A finite second place. -/
theorem second_fin (hq : q.Prime) {v u : Place k} (huv : u ≠ v) {B : Finset (Place k)}
    (huB : u ∉ B) (hu : LocSq u d) {a : QE d} (ha : ord (homV hu a) = 1) :
    ∃ r : Place F ⊕ InfinitePlace F,
      (∀ p : Place F, und k (und (QE d) p) = v →
        Second q (algebraMap (QE d) F a) p (above F (above (QE d) B)) r) ∧
      ∀ r', r = .inl r' → und k (und (QE d) r') = u := by
  obtain ⟨w, hw⟩ := exists_ind' (j := algebraMap k (QE d)) (homV_sc hu)
  have hwu : und k w = u := hw.und_eq (homV_sc hu)
  obtain ⟨W, rfl⟩ := exists_und_eq F w
  refine ⟨.inl W, fun p hp => ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro rfl; exact huv (hwu.symm.trans hp)
  · intro h; exact huB (hwu ▸ mem_above.1 (mem_above.1 h))
  · exact not_dvd_ordv_ext hq (cyc_finrank_lt q (QE d) F hq) W (by rw [hw.ordv, ha]; exact not_dvd_one hq)
  · rintro _ ⟨⟩; exact hwu

omit [IsGalois (QE d) F] in
/-- A real second place. -/
theorem second_real (hq2 : q = 2) {v : Place k} {B : Finset (Place k)} (f : k →+* ℝ)
    {s : ℝ} (hs : s * s = f d) {a : QE d} (ha : homE f s hs a < 0) :
    ∃ r : Place F ⊕ InfinitePlace F,
      (∀ p : Place F, und k (und (QE d) p) = v →
        Second q (algebraMap (QE d) F a) p (above F (above (QE d) B)) r) ∧
      ∀ r', r ≠ .inl r' := by
  subst hq2
  obtain ⟨g, hg⟩ := exists_ext (F := F) (homE f s hs) (IsPrimitiveRoot.neg_one (R := ℝ) 0 (by norm_num))
  let φ : F →+* ℂ := Complex.ofRealHom.comp g
  have hφ : ComplexEmbedding.IsReal φ := ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => by
    simp [φ, ComplexEmbedding.conjugate_coe_eq])
  refine ⟨.inr (InfinitePlace.mk φ), fun _ _ => ⟨rfl, InfinitePlace.isReal_mk_iff.2 hφ, ?_⟩,
    by simp⟩
  rw [InfinitePlace.embedding_mk_eq_of_isReal hφ]
  change g _ < 0
  rwa [hg]

omit [IsGalois (QE d) F] in
/-- The first choice of `t`, with a second place. -/
theorem exists_first (hq : q.Prime) {v : Place k} (hv : LocSq v d) {B : Finset (Place k)}
    (hvB : v ∉ B) (n : ℕ) {σ : Option (Place k)} (hσ : Sink q d B σ) (hσv : σ ≠ some v) :
    ∃ (t : k) (r : Place F ⊕ InfinitePlace F), (∀ u ∈ B, Sm n (emb u t)) ∧
      ord (homV hv (quoE (xt t))) = 1 ∧
      (∀ p : Place F, und k (und (QE d) p) = v →
        Second q (algebraMap (QE d) F (quoE (xt t))) p (above F (above (QE d) B)) r) ∧
      ∀ r', r = .inl r' → σ = some (und k (und (QE d) r')) := by
  classical
  rcases σ with _ | u
  · obtain ⟨hq2, w, hw, hdw⟩ := hσ
    set f := InfinitePlace.embedding_of_isReal hw
    have hfd : 0 < f d := by
      rwa [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_re] at hdw
    have hs : √(f d) * √(f d) = f d := Real.mul_self_sqrt hfd.le
    obtain ⟨t, N, hN, ht⟩ := exists_t (d := d) {v} B (by simpa using hv) (by simpa using hvB) n
    obtain ⟨R, hR⟩ := exists_nat_gt (|f t| + 1 / f d + 1)
    obtain ⟨h1, h2⟩ := ht R
    set T := t + ((N * R : ℕ) : k) with hT
    have hbig : 1 < f d * f T ^ 2 := by
      have hNR : (R : ℝ) ≤ ((N * R : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left R hN
      have hT1 : 1 / f d + 1 < f T := by
        rw [hT, map_add, map_natCast]; linarith [neg_abs_le (f t)]
      have hpos : 0 < 1 / f d := by positivity
      have h3 : 1 < f d * f T := by
        have := mul_lt_mul_of_pos_left hT1 hfd
        rw [mul_add, mul_one_div_cancel hfd.ne'] at this; linarith
      nlinarith
    obtain ⟨r, hr, hr'⟩ := second_real (F := F) (v := v) (B := B) hq2 f hs (a := quoE (xt T)) (by
      rw [homE_xt]
      have : (1 + f T * √(f d)) * (1 - f T * √(f d)) < 0 := by
        nlinarith
      rcases mul_neg_iff.1 this with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact div_neg_of_pos_of_neg h h'
      · exact div_neg_of_neg_of_pos h h')
    exact ⟨T, r, fun u hu => (h2 u hu).1, h1 v (Finset.mem_singleton_self v), hr, fun r' e => absurd e (hr' r')⟩
  · obtain ⟨huB, hu⟩ := hσ
    have huv : u ≠ v := fun e => hσv (by rw [e])
    obtain ⟨t, N, -, ht⟩ := exists_t (d := d) {v, u} B (by simp [hv, hu])
      (by simp [hvB, huB]) n
    obtain ⟨h1, h2⟩ := ht 0
    obtain ⟨r, hr, hr'⟩ := second_fin (F := F) hq huv huB hu (h1 u (by simp))
    exact ⟨_, r, fun u hu => (h2 u hu).1, h1 v (by simp), hr, fun r' e => by rw [hr' r' e]⟩

/-- The core of `TorusRecip`. -/
theorem torusRecip_aux (K : KummerPair F) (hq : q.Prime) (B : Finset (Place k)) (n : ℕ)
    (σ : Option (Place k)) (c : ∀ v : Place k, Kv v → Kv v → ZMod q) (hσ : Sink q d B σ)
    (hC : ∀ v, Counted B σ v → Good q v ∧ v.valuation k d = 1 ∧ TameSym v (c v))
    (hsum : ∀ x y : k × k, qnrd d x ≠ 0 → qnrd d y = 1 → (∀ v ∈ B, QNear v n x ∧ QNear v n y) →
      ∀ T : Finset (Place k), (∀ v ∉ T, Counted B σ v → QUnit v d x ∧ QUnit v d y) →
        ∑ v ∈ T, (@ite _ (Counted B σ v) (Classical.propDecidable _)
          (term v d (c v) x y) 0) = 0)
    {v : Place k} (hcv : Counted B σ v) (hv : LocSq v d) : SymZero (c v) := by
  classical
  obtain ⟨hg, -, C⟩ := hC v hcv
  by_cases hdv : q ∣ resCard v - 1
  swap
  · exact C.dvd hdv
  obtain ⟨t, r, htB, ht1, hr, hrσ⟩ := exists_first (F := F) hq hv hcv.1 n hσ hcv.2
  obtain ⟨N, hN, hD⟩ := exists_deepNat B (depthD d n)
  have hD0 : (N : k) ≠ 0 := by exact_mod_cast hN.ne'
  have hx0 := xt_ne_zero (d := d) t
  have ha0 := QuaternionKernel.Squares.quoE_ne_zero hx0
  have hai := cj_quoE hx0
  obtain ⟨s, hs, hsB, hs1, hs2, ⟨hs3, z, hz⟩, hso⟩ := descent K hq hg hdv (homV_sc hv) ha0
    hai ht1 B hcv.1 hD0 (fun u hu => intAt_iff_sm.2
      ((sm_ord _).mono (le_trans (by unfold depthD; have := ord_nonneg_two (F := Kv u)
                                     have := abs_nonneg (ord (emb u d)); omega) (hD u hu))))
    r hr (fun r' e e' => hcv.2 (e' ▸ hrσ r' e))
  have hy1 : qnrd d (crd (quoE s)) = 1 := by
    rw [qnrd_crd]; exact QuaternionKernel.Squares.nm_quo (QuaternionKernel.Squares.nmE_ne_zero hs)
  have hxn : qnrd d (crd (xt t : QE d)) ≠ 0 := by
    rw [qnrd_crd]; exact QuaternionKernel.Squares.nmE_ne_zero hx0
  set T := insert v (supp d (crd (xt t : QE d)) ∪ supp d (crd (quoE s))) with hT
  have hS := hsum (crd (xt t : QE d)) (crd (quoE s)) hxn hy1
    (fun u hu => ⟨qnear_xt (htB u hu),
      qnear_quoE hD0 (hD u hu) hs fun w hw => hsB w (hw ▸ hu)⟩) T
    (fun u hu _ => ⟨qunit_of_notMem hxn fun h => hu (by simp [hT, h]),
      qunit_of_notMem (by rw [hy1]; exact one_ne_zero) fun h => hu (by simp [hT, h])⟩)
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_insert_self _ _), ite_eq_left hcv,
    term_crd hv _ hx0 hs] at hS
  · have ha0' := map_ne (homV hv) ha0
    have hb0 := ne_zero_of_unit hs1
    have hb0' := ne_zero_of_unit hs3
    rw [div_eq_mul_inv, C.mul_right _ _ _ ha0' hb0 (inv_ne_zero hb0'),
      TS.of_pow C (rc_good hg) hq.ne_zero ha0' (inv_ne_zero hb0') (z := z⁻¹)
        (by rw [inv_pow, hz]), add_zero] at hS
    exact TS.symZero_of C hq hg ha0' ht1 hs1 hs2 hS
  · intro u _ huv
    split_ifs with hcu
    · by_cases hu : LocSq u d
      · rw [term_crd hu _ hx0 hs]
        obtain ⟨hgu, -, Cu⟩ := hC u hcu
        have h1 := map_ne (homV hu) ha0
        have h2 := map_ne (homV hu) hs
        have h3 := map_ne (homV hu) (QuaternionKernel.Squares.cjE_ne_zero hs)
        by_cases hdu : q ∣ resCard u - 1
        swap
        · exact Cu.dvd hdu _ _ h1 (div_ne_zero h2 h3)
        have hru : ∀ r', r = .inl r' → und k (und (QE d) r') ≠ u := fun r' e e' =>
          hcu.2 (e' ▸ hrσ r' e)
        have o1 := hso u huv hcu.1 hru hgu hdu _ (homV_sc hu)
        have o2 := (hso u huv hcu.1 hru hgu hdu _ (cjH_sc (homV_sc hu))).inv
        rw [cjH_apply, cjH_apply, hai, map_inv₀, inv_inv] at o2
        rw [div_eq_mul_inv]
        exact (o1.mul h2 (inv_ne_zero h3) o2).eq_zero Cu hgu hq.ne_zero h1
          (mul_ne_zero h2 (inv_ne_zero h3))
      · rw [term, ite_eq_right hu]
    · rfl

end Main

/-- **Uniqueness of the product formula on a quadratic torus.** -/
theorem torusRecip (K : ∀ (F : Type) [Field F] [NumberField F], KummerPair F) :
    TorusRecip k := by
  intro q hq d hd B n σ c hσ hC hsum v hcv hv
  have : Fact (¬ IsSquare d) := ⟨hd⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : IsGalois (QE d) (CyclotomicField q (QE d)) :=
    IsCyclotomicExtension.isGalois {q} (QE d) (CyclotomicField q (QE d))
  exact torusRecip_aux (K (CyclotomicField q (QE d))) hq B n σ c hσ hC hsum hcv hv

end TameCover

end
