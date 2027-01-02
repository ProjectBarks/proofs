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

public import ThinPart.LevelTheory.TorWall
public import ThinPart.Shared.Gen.Frob

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # The ultraproduct of the algebraic closures of finite fields with its Frobenius -/

open LevelTheory.Loc LevelTheory.Loc.UP Filter
open Shared.Gen (Frob)

section Fin1
variable {E : Type} [Field E]

open Polynomial in
/-- At most `q` elements satisfy `a ^ q = a`. -/
theorem card_fix_le {q : ℕ} (hq : 1 < q) (s : Finset E) (hs : ∀ a ∈ s, a ^ q = a) :
    s.card ≤ q := by
  classical
  refine (card_le_card (t := (X ^ q - X : E[X]).roots.toFinset) fun a ha => ?_).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_X_pow_sub_X hq).le))
  simpa [mem_roots (X_pow_sub_X_ne_zero hq), sub_eq_zero] using hs a ha

variable {K : Type} [Field K] [Fintype K] [Algebra K E]

theorem exists_of_pow_card {a : E} (ha : a ^ Fintype.card K = a) : ∃ b : K, algebraMap K E b = a := by
  classical
  by_contra h
  have := card_fix_le Fintype.one_lt_card (insert a (univ.image (algebraMap K E))) fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact ha
    · obtain ⟨b, -, rfl⟩ := mem_image.1 hx
      rw [← map_pow, FiniteField.pow_card]
  rw [card_insert_of_notMem (by simpa using h), card_image_of_injective _ (algebraMap K E).injective,
    card_univ] at this
  omega

variable [IsAlgClosed E]

open Polynomial in
theorem exists_fix_not_fix (p : ℕ) [CharP E p] {q q' : ℕ} (hp : p ∣ q') (hq : 1 < q)
    (hlt : q < q') : ∃ a : E, a ^ q' = a ∧ a ^ q ≠ a := by
  classical
  have hq' : 1 < q' := hq.trans hlt
  have hsep : (X ^ q' - X : E[X]).Separable := by
    use 1, X ^ q' - X - 1
    rw [← CharP.cast_eq_zero_iff E[X] p] at hp
    rw [derivative_sub, derivative_X_pow, derivative_X, C_eq_natCast, hp]
    ring
  by_contra h
  push Not at h
  have := card_fix_le hq (X ^ q' - X : E[X]).roots.toFinset fun a ha => h a (by
    simpa [mem_roots (X_pow_sub_X_ne_zero hq'), sub_eq_zero] using ha)
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_X hq'] at this
  omega

theorem exists_lang {q : ℕ} (hq : 1 < q) {c : E} (hc : c ≠ 0) : ∃ s : E, s ≠ 0 ∧ c * s ^ q = s := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (n := k) (by omega)
  refine ⟨s, fun h => ?_, ?_⟩
  · rw [h, zero_pow (by omega)] at hs; exact inv_ne_zero hc hs.symm
  · rw [pow_succ, hs, ← _root_.mul_assoc, mul_inv_cancel₀ hc, one_mul]

end Fin1

/-- An ultraproduct of other fields along the same ultrafilter. -/
@[reducible] def upOf (W : UP) (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, CharP (F n) (W.p n)] : UP :=
  have := nullIdeal_max (k := F) W.U
  let K := (∀ n, F n) ⧸ nullIdeal F W.U
  letI : Field K := Ideal.Quotient.field _
  let π : (∀ n, F n) →+* K := Ideal.Quotient.mk _
  have hz : ∀ a, π a = 0 ↔ ∀ᶠ n in (W.U : Filter ℕ), a n = 0 :=
    fun _ => Ideal.Quotient.eq_zero_iff_mem
  have : CharZero K := charZero_of_inj_zero fun m hm => by
    rw [← map_natCast π m, hz] at hm
    by_contra hne
    obtain ⟨j, h1, h2⟩ := (hm.and (W.ev_gt m)).exists
    have h3 : (m : F j) = 0 := by simpa using h1
    have h4 := (CharP.cast_eq_zero_iff (F j) (W.p j) m).1 h3
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h4) (by omega)
  ⟨W.p, F, W.U, W.tendsto, K, π, Ideal.Quotient.mk_surjective, hz⟩

/-- A homomorphism of ultraproducts induced componentwise. -/
def upHom (W V : UP) (hU : V.U = W.U) (f : ∀ n, W.F n →+* V.F n) : W.K →+* V.K :=
  RingHom.liftOfSurjective W.π W.surj' ⟨V.π.comp (RingHom.pi fun n => (f n).comp
    (Pi.evalRingHom W.F n)), fun a ha => by
      rw [RingHom.mem_ker, zero_iff] at ha
      change V.π _ = 0
      rw [zero_iff, Ev, hU]
      exact ha.mono fun n hn => by simp [hn]⟩

theorem upHom_π (W V : UP) (hU : V.U = W.U) (f : ∀ n, W.F n →+* V.F n) (a : ∀ n, W.F n) :
    upHom W V hU f (W.π a) = V.π fun n => f n (a n) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

theorem upHom_v (W V : UP) (hU : V.U = W.U) (f : ∀ n, W.F n →+* V.F n) {σ : Type}
    (a : ∀ n, σ → W.F n) : upHom W V hU f ∘ W.v a = V.v fun n => f n ∘ a n :=
  funext fun _ => upHom_π ..

theorem upHom_m (W V : UP) (hU : V.U = W.U) (f : ∀ n, W.F n →+* V.F n) {D : ℕ}
    (a : ∀ n, Mat D (W.F n)) : (W.m D a).map (upHom W V hU f) = V.m D fun n => (a n).map (f n) :=
  Matrix.ext fun _ _ => upHom_π W V hU f _

theorem upHom_b (W V : UP) (hU : V.U = W.U) (f : ∀ n, W.F n →+* V.F n) {D : ℕ}
    (a : ∀ n, Bracket D (W.F n)) :
    (W.b a).map (upHom W V hU f) = V.b fun n => (a n).map (f n) := by
  funext i j l; exact upHom_π ..

section Up
variable {W : UP} {D : ℕ}

theorem π_rat (q : ℚ) : W.π (fun n => (q : W.F n)) = q := by
  simp only [Rat.cast_def, div_eq_mul_inv, π_mul, π_inv, π_natCast]
  rw [show W.π (fun n => (q.num : W.F n)) = q.num from map_intCast W.π _]

theorem m_nilExp (a : ∀ n, Mat D (W.F n)) : W.m D (fun n => nilExp (a n)) = nilExp (W.m D a) := by
  simp only [nilExp, m_sum, m_smul, m_pow, π_inv, π_natCast]

theorem m_prod {k : ℕ} (a : Fin k → ∀ n, Mat D (W.F n)) :
    W.m D (fun n => (List.ofFn fun i => a i n).prod) =
      (List.ofFn fun i => W.m D (a i)).prod := by
  rw [show (fun n => (List.ofFn fun i => a i n).prod) = (List.ofFn a).prod from
    funext fun n => by
      rw [show ((List.ofFn a).prod n) = _ from
        map_list_prod (Pi.evalMonoidHom (fun n => Mat D (W.F n)) n) _, List.map_ofFn]; rfl,
    map_list_prod, List.map_ofFn]; rfl

theorem m_iso (c c' : ∀ n, Bracket D (W.F n)) (g : ∀ n, Mat D (W.F n)) :
    (∀ x y, W.m D g *ᵥ br (W.b c) x y = br (W.b c') (W.m D g *ᵥ x) (W.m D g *ᵥ y)) ↔
      W.Ev fun n => ∀ x y, g n *ᵥ br (c n) x y = br (c' n) (g n *ᵥ x) (g n *ᵥ y) := by
  refine ⟨fun h => ev_all fun x => ev_all fun y => ?_, fun h x y => ?_⟩
  · simpa [← v_eq, b_br, m_mulVec] using h (W.v x) (W.v y)
  · obtain ⟨x, rfl⟩ := v_surj x; obtain ⟨y, rfl⟩ := v_surj y
    simpa [← v_eq, b_br, m_mulVec] using h.mono fun n hn => hn (x n) (y n)

end Up

/-- The compactness principle for finite fields of prime characteristic. -/
theorem large_of_upF {P : ∀ (F : Type) [Field F], ℕ → Prop}
    (h : ∀ (W : UP) [∀ n, Fintype (W.F n)] [∀ n, Fact (W.p n).Prime],
      ∀ᶠ n in (W.U : Filter ℕ), P (W.F n) (W.p n)) :
    Large fun F _ p => Finite F → p.Prime → P F p := by
  by_contra hc
  unfold Large at hc
  push Not at hc
  choose F fld p chr hlt fin pr hP using hc
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have ht : Tendsto p U atTop := by
    have h1 : Tendsto p atTop atTop := tendsto_atTop_mono (fun j => (hlt j).le) tendsto_id
    have h2 : (U : Filter ℕ) ≤ atTop := by
      rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
    exact h1.mono_left h2
  have := nullIdeal_max (k := F) U
  let K := (∀ n, F n) ⧸ nullIdeal F U
  let : Field K := Ideal.Quotient.field _
  let π : (∀ n, F n) →+* K := Ideal.Quotient.mk _
  have hz : ∀ a, π a = 0 ↔ ∀ᶠ n in (U : Filter ℕ), a n = 0 :=
    fun _ => Ideal.Quotient.eq_zero_iff_mem
  have : CharZero K := charZero_of_inj_zero fun m hm => by
    rw [← map_natCast π m, hz] at hm
    by_contra hne
    obtain ⟨j, h1, h2⟩ := (hm.and (ht.eventually_gt_atTop m)).exists
    have h3 : (m : F j) = 0 := by simpa using h1
    have h4 := (CharP.cast_eq_zero_iff (F j) (p j) m).1 h3
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h4) (by omega)
  obtain ⟨n, hn⟩ := (@h ⟨p, F, U, ht, K, π, Ideal.Quotient.mk_surjective, hz⟩
    (fun n => Fintype.ofFinite _) fun n => ⟨pr n⟩).exists
  exact hP n hn


/-! ### The Frobenius -/

/-- A pair of ultraproducts: finite fields and their algebraic closures. -/
structure UP2 where
  W : UP
  V : UP
  hU : V.U = W.U
  hp : V.p = W.p
  [fin : ∀ n, Fintype (W.F n)]
  [pr : ∀ n, Fact (W.p n).Prime]
  [alg : ∀ n, Algebra (W.F n) (V.F n)]
  [cl : ∀ n, IsAlgClosed (V.F n)]
  [al : ∀ n, Algebra.IsAlgebraic (W.F n) (V.F n)]

attribute [instance] UP2.fin UP2.pr UP2.alg UP2.cl UP2.al

instance upChr (W : UP) (n : ℕ) : CharP (AlgebraicClosure (W.F n)) (W.p n) :=
  charP_of_injective_algebraMap (algebraMap (W.F n) _).injective _

/-- The compactness principle for finite fields and their algebraic closures. -/
theorem large_of_up2 {P : ∀ (F : Type) [Field F] (E : Type) [Field E] [Algebra F E], ℕ → Prop}
    (h : ∀ T : UP2, ∀ᶠ n in (T.W.U : Filter ℕ), P (T.W.F n) (T.V.F n) (T.W.p n)) :
    Large fun F _ p => Finite F → p.Prime → P F (AlgebraicClosure F) p :=
  large_of_upF fun W _ _ => h ⟨W, upOf W fun n => AlgebraicClosure (W.F n), rfl, rfl⟩

namespace UP2
variable (T : UP2)

instance : IsAlgClosed T.V.K := isAlgClosed (Eventually.of_forall T.cl)

/-- The componentwise embedding. -/
abbrev f (n : ℕ) : T.W.F n →+* T.V.F n := algebraMap _ _

/-- The embedding into the ultraproduct of the closures. -/
def F : T.W.K →+* T.V.K := upHom T.W T.V T.hU T.f

/-- The Frobenius in each component. -/
def frb (n : ℕ) : T.V.F n ≃+* T.V.F n :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic (T.W.F n) _).toRingEquiv

/-- The Frobenius of the ultraproduct. -/
def σ : T.V.K ≃+* T.V.K :=
  RingEquiv.ofRingHom (upHom T.V T.V rfl fun n => (T.frb n).toRingHom)
    (upHom T.V T.V rfl fun n => (T.frb n).symm.toRingHom)
    (RingHom.ext fun x => by
      obtain ⟨a, rfl⟩ := surj x
      rw [RingHom.comp_apply, upHom_π, upHom_π]
      exact congrArg T.V.π (funext fun n => (T.frb n).apply_symm_apply _))
    (RingHom.ext fun x => by
      obtain ⟨a, rfl⟩ := surj x
      rw [RingHom.comp_apply, upHom_π, upHom_π]
      exact congrArg T.V.π (funext fun n => (T.frb n).symm_apply_apply _))

variable {T}

theorem ev_iff {P : ℕ → Prop} : T.V.Ev P ↔ T.W.Ev P := by rw [Ev, Ev, T.hU]

theorem F_π (a : ∀ n, T.W.F n) : T.F (T.W.π a) = T.V.π fun n => T.f n (a n) := upHom_π ..

theorem F_v {ι : Type} (a : ∀ n, ι → T.W.F n) : T.F ∘ T.W.v a = T.V.v fun n => T.f n ∘ a n :=
  upHom_v ..

theorem F_m {D : ℕ} (a : ∀ n, Mat D (T.W.F n)) :
    (T.W.m D a).map T.F = T.V.m D fun n => (a n).map (T.f n) := upHom_m ..

theorem F_b {D : ℕ} (a : ∀ n, Bracket D (T.W.F n)) :
    (T.W.b a).map T.F = T.V.b fun n => (a n).map (T.f n) := upHom_b ..

theorem σ_π (a : ∀ n, T.V.F n) :
    T.σ (T.V.π a) = T.V.π fun n => a n ^ Fintype.card (T.W.F n) :=
  upHom_π T.V T.V rfl (fun n => (T.frb n).toRingHom) a

theorem σ_iter (m : ℕ) (a : ∀ n, T.V.F n) :
    T.σ^[m] (T.V.π a) = T.V.π fun n => a n ^ Fintype.card (T.W.F n) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, σ_π]; simp only [pow_succ, pow_mul]

theorem σ_F (a : T.W.K) : T.σ (T.F a) = T.F a := by
  obtain ⟨a, rfl⟩ := surj a
  rw [F_π, σ_π]
  exact congrArg _ (funext fun n => by rw [← map_pow, FiniteField.pow_card])

theorem F_surj (a : T.V.K) (h : T.σ a = a) : ∃ b, T.F b = a := by
  obtain ⟨a, rfl⟩ := surj a
  rw [σ_π, eq_iff] at h
  obtain ⟨b, hb⟩ := ev_ex (α := T.W.F) (P := fun n b => T.f n b = a n)
    (h.mono fun n hn => exists_of_pow_card hn)
  exact ⟨T.W.π b, by rw [F_π]; exact eq_iff.2 hb⟩

theorem frob : Frob T.σ where
  ord m hm l hl hlm := by
    obtain ⟨a, ha⟩ := ev_ex (U := T.V.U) (α := T.V.F)
      (P := fun n a => a ^ Fintype.card (T.W.F n) ^ m = a ∧ a ^ Fintype.card (T.W.F n) ^ l ≠ a)
      (Eventually.of_forall fun n => by
        obtain ⟨q, _, k, hpr, e⟩ := FiniteField.card' (T.W.F n)
        have : CharP (T.V.F n) q := charP_of_injective_algebraMap (T.f n).injective _
        refine exists_fix_not_fix q ?_ (Nat.one_lt_pow hl.ne' Fintype.one_lt_card)
          (Nat.pow_lt_pow_right Fintype.one_lt_card hlm)
        rw [e, ← pow_mul]; exact dvd_pow_self _ (Nat.mul_ne_zero k.ne_zero hm.ne'))
    refine ⟨T.V.π a, ?_, ?_⟩
    · rw [σ_iter, eq_iff]; exact ha.mono fun _ h => h.1
    · rw [σ_iter, ne_iff]; exact ha.mono fun _ h => h.2
  lang m c hm hc := by
    obtain ⟨c, rfl⟩ := surj c
    obtain ⟨s, hs⟩ := ev_ex (U := T.V.U) (α := T.V.F)
      (P := fun n s => s ≠ 0 ∧ c n * s ^ Fintype.card (T.W.F n) ^ m = s)
      ((ne_zero_iff.1 hc).mono fun n hn =>
        exists_lang (Nat.one_lt_pow hm.ne' Fintype.one_lt_card) hn)
    refine ⟨T.V.π s, ne_zero_iff.2 (hs.mono fun _ h => h.1), ?_⟩
    rw [σ_iter, ← π_mul, eq_iff]; exact hs.mono fun _ h => h.2

end UP2


end

end LieArith.Cv
