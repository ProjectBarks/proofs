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

public import OddDegreeKernel.Metaplectic.Fld
public import OddDegreeKernel.Metaplectic.Dec
import all OddDegreeKernel.Metaplectic.Fld
import all OddDegreeKernel.Metaplectic.Dec

/-! # The product formula on an embedded torus -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace CoverPart

open WithZero Polynomial Matrix NumberField
open OddDegreeKernel Inputs LayerPart.Ord
open Inputs.MN (Pl vl Abv Sm Nr Spl)
open Classical

/-! ### Transfer of depth -/

theorem abv_self (v : Place) : Abv v.prime v := abv_iff_dvd.2 dvd_rfl

theorem eq_of_abv {v w : Place} (h : Abv v.prime w) : w = v :=
  prime_injective ((Nat.prime_dvd_prime_iff_eq (prime_prime w) (prime_prime v)).1
    (abv_iff_dvd.1 h))

theorem sm_prime {v : Place} {k : ℕ} {r : ℚ} : Sm v.prime k r ↔ VDeep v k (r : Kv v) := by
  have key : vl v r ≤ vl v (v.prime : ℚ) ^ k ↔ VDeep v k (r : Kv v) := by
    rw [← valued_ratCast, ← valued_ratCast, Rat.cast_natCast, valued_prime, ← WithZero.exp_nsmul]
    simp [VDeep]
  refine ⟨fun h => key.1 (h v (abv_self v)), fun h w hw => ?_⟩
  obtain rfl := eq_of_abv hw
  exact key.2 h

theorem sm_prime_of {K : Type} [Field K] [NumberField K] {m k : ℕ} {x : K} (h : Sm m k x)
    {v : Place} (hv : Abv m v) : Sm v.prime k x := fun w hw => by
  have hw' : Abv m w := (MN.abv_under (K := ℚ) w).1 (by
    have := (MN.abv_under (K := ℚ) w).2 hw
    rwa [show w.under (𝓞 ℚ) = v from eq_of_abv this])
  refine (h w hw').trans (pow_le_pow_left' ?_ k)
  obtain ⟨n, hn⟩ := abv_iff_dvd.1 hv
  rw [hn, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right' (MN.vl_natCast_le w n)

theorem finite_not_sm {K : Type} [Field K] [NumberField K] (x : K) :
    {v : Place | ¬ Sm v.prime 0 x}.Finite :=
  ((MN.finite_not_le_one x).image (und ℚ)).subset fun v hv => by
    simp only [Set.mem_ofPred_eq, Sm, not_forall, pow_zero] at hv
    obtain ⟨w, hw, h⟩ := hv
    exact ⟨w, h, eq_of_abv ((MN.abv_under (K := ℚ) w).2 hw)⟩

/-! ### Coordinates in the power basis -/

/-- `∑ a j • z ^ j`. -/
def pw' {n : ℕ} {A : Type} [Ring A] [Algebra ℚ A] (z : A) (a : Fin n → ℚ) : A :=
  ∑ j : Fin n, a j • z ^ (j : ℕ)

/-- The coordinates of `p` in the power basis. -/
def co' (n : ℕ) (f p : ℚ[X]) : Fin n → ℚ := fun j => (p %ₘ f).coeff j

theorem pw'_co' {n : ℕ} {f : ℚ[X]} (hm : f.Monic) (hd : f.natDegree = n) (hn : n ≠ 0)
    {A : Type} [Ring A] [Algebra ℚ A] {z : A} (hz : aeval z f = 0) (p : ℚ[X]) :
    pw' z (co' n f p) = aeval z p := by
  have h : (p %ₘ f).natDegree < n := by
    rw [← hd]; exact natDegree_modByMonic_lt p hm fun e => hn (by rw [← hd, e, natDegree_one])
  rw [← aeval_modByMonic_eq_self_of_root (p := p) hz, aeval_eq_sum_range' h,
    ← Fin.sum_univ_eq_sum_range]
  rfl

namespace Tor.Gen

variable {n : ℕ} {E : Tor n} {f : ℚ[X]} (G : E.Gen f)
include G

/-- The coordinates are fixed linear combinations of the conjugates. -/
theorem exists_inv (hn : n ≠ 0) : ∃ b : Fin n → Fin n → E.M, ∀ (p : ℚ[X]) (j : Fin n),
    algebraMap ℚ E.M (co' n f p j) = ∑ i, b j i * E.rep i (aeval E.θ p) := by
  let V : Matrix (Fin n) (Fin n) E.M := vandermonde fun i => E.rep i E.θ
  let B : Matrix (Fin n) (Fin n) E.M := V⁻¹
  have hV : B * V = 1 := nonsing_inv_mul V (isUnit_iff_ne_zero.2
    (det_vandermonde_ne_zero_iff.2 E.inj))
  refine ⟨fun j i => B j i, fun p j => ?_⟩
  let a : Fin n → E.M := fun j => algebraMap ℚ E.M (co' n f p j)
  have h : (fun i => E.rep i (aeval E.θ p)) = V *ᵥ a := funext fun i => by
    rw [← aeval_algHom_apply, ← pw'_co' G.monic G.deg hn (G.root' _)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Algebra.smul_def, mul_comm]; rfl
  have := congrFun (show B *ᵥ (fun i => E.rep i (aeval E.θ p)) = a by
    rw [h, mulVec_mulVec, hV, one_mulVec]) j
  exact this.symm

end Tor.Gen

theorem exists_loss {Z : Setup} {E : Tor Z.n} {f : ℚ[X]} (G : E.Gen f) {x : Z.D}
    (hx : aeval x f = 0) :
    ∃ l : Place → ℕ, {v | l v ≠ 0}.Finite ∧
      ∀ v (k : ℕ) (p : ℚ[X]), Sm v.prime (k + l v) (aeval E.θ p) →
        Dp v k (Z.loc v (aeval x p)) := by
  obtain ⟨b, hb⟩ := G.exists_inv (n_ne Z)
  let b' : Fin Z.n × Fin Z.n → E.M := fun t => b t.1 t.2
  let d : Fin Z.n → Z.D := fun j => x ^ (j : ℕ)
  have key : ∀ (v : Place) (j n k : ℕ), (∀ t, Sm v.prime 0 ((v.prime : E.M) ^ j * b' t)) →
      (∀ i, Dp v (-n) (Z.loc v (d i))) → ∀ p, Sm v.prime (k + (n + j)) (aeval E.θ p) →
      Dp v k (Z.loc v (aeval x p)) := fun v j n k hj hn p hp => by
    rw [← pw'_co' G.monic G.deg (n_ne Z) hx, pw', map_sum]
    refine dp_sum _ fun i _ => ?_
    rw [loc_smul]
    rw [← add_assoc] at hp
    have hc : Sm v.prime (k + n) (co' Z.n f p i) := by
      rw [← MN.sm_algebraMap_iff (L := E.M), hb]
      exact MN.sm_sum _ _ fun t _ => by
        rw [mul_comm]
        exact MN.Sm.mul_bd (prime_prime v).ne_zero (hp.aut (E.rep t)) (hj (i, t))
    have := Dp.smul (sm_prime.1 hc) (hn i)
    rw [show ((k + n : ℕ) : ℤ) + -n = k by push_cast; ring] at this
    rwa [kv, eq_ratCast]
  have ex : ∀ v : Place, ∃ l : ℕ, ((∀ t, Sm v.prime 0 (b' t)) →
      (∀ i, Dp v 0 (Z.loc v (d i))) → l = 0) ∧
      ∀ (k : ℕ) p, Sm v.prime (k + l) (aeval E.θ p) → Dp v k (Z.loc v (aeval x p)) :=
    fun v => by
    by_cases h : (∀ t, Sm v.prime 0 (b' t)) ∧ ∀ i, Dp v 0 (Z.loc v (d i))
    · exact ⟨0, fun _ _ => rfl, fun k => key v 0 0 k (by simpa using h.1)
        (by simpa using h.2)⟩
    obtain ⟨j, hj⟩ := MN.exists_sm_mul_all (prime_prime v).ne_zero b'
    obtain ⟨n, hn⟩ := exists_dp_all fun i => Z.loc v (d i)
    exact ⟨n + j, fun h1 h2 => absurd ⟨h1, h2⟩ h, fun k => key v j n k hj hn⟩
  choose l hl hl' using ex
  refine ⟨l, ((Set.finite_iUnion fun t => finite_not_sm (b' t)).union
    (Set.finite_iUnion fun i => finite_not_dp (d i))).subset fun v hv => ?_, hl'⟩
  by_contra hc
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_not] at hc
  exact hv (hl v hc.1 hc.2)

/-! ### Diagonalization -/

theorem aeval_diagonal {n : ℕ} {F : Type} [Field F] [Algebra ℚ F] (r : Fin n → F) (p : ℚ[X]) :
    aeval (diagonal r) p = diagonal fun i => aeval (r i) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, diagonal_add]
  | monomial m c =>
    simp only [aeval_monomial, diagonal_pow]
    rw [Matrix.algebraMap_eq_diagonal, diagonal_mul_diagonal]; rfl

theorem semiconj_aeval {A : Type} [Ring A] [Algebra ℚ A] {a u w : A} (h : SemiconjBy a u w)
    (p : ℚ[X]) : SemiconjBy a (aeval u p) (aeval w p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact hp.add_right hq
  | monomial m c =>
    rw [aeval_monomial, aeval_monomial]
    exact SemiconjBy.mul_right (Algebra.commutes c a).symm (h.pow_right m)

/-- A root of `f` in `D`. -/
structure Rt (Z : Setup) (f : ℚ[X]) where
  x : Z.D
  root : aeval x f = 0

/-- An element of norm one of `ℚ(θ)`. -/
structure TE {n : ℕ} (E : Tor n) where
  p : ℚ[X]
  y : E.Mˣ
  hy : aeval E.θ p = y
  nrm : ∏ i, E.rep i (y : E.M) = 1

/-- `t_ρ(x)` as an element of the torus. -/
def TE.mk' {n : ℕ} (E : Tor n) (ρ : E.M ≃ₐ[ℚ] E.M) (x : E.Mˣ) : TE E where
  p := (Tor.exists_poly_of_fix (E.fix_tt ρ x)).choose
  y := E.tt ρ x
  hy := (Tor.exists_poly_of_fix (E.fix_tt ρ x)).choose_spec
  nrm := by simpa using congrArg Units.val (E.prod_tt ρ x)

theorem TE.aeval_rep {n : ℕ} {E : Tor n} (t : TE E) (g : E.M ≃ₐ[ℚ] E.M) :
    aeval (g E.θ) t.p = g t.y := by rw [aeval_algHom_apply, t.hy]

namespace Rt

variable {Z : Setup} {E : Tor Z.n} {f : ℚ[X]} (R : Rt Z f) (G : E.Gen f)
include G

theorem chr_eq : chr R.x = f :=
  eq_of_monic_of_dvd_of_natDegree_le G.monic (chr_monic R.x)
    ((minpoly.eq_of_irreducible_of_monic G.irr R.root G.monic).dvd.trans
      (minpoly.dvd ℚ _ (aeval_chr _)))
    (by rw [chr_natDegree, G.deg])

/-- Simultaneous diagonalization of `ℚ(x)`. -/
theorem exists_diag {F : Type} [Field F] [Algebra ℚ F] (ψ : Z.D →ₐ[ℚ] Mat Z.n F)
    {r : Fin Z.n → F} (hr : Function.Injective r) (h : ∀ i, aeval (r i) f = 0) :
    ∃ k : SLn Z.n F, ∀ p : ℚ[X], ψ (aeval R.x p) * (k : Mat Z.n F) =
      (k : Mat Z.n F) * diagonal fun i => aeval (r i) p := by
  obtain ⟨k, hk⟩ := LayerPart.Dg.exists_diag_of_prodX (U := ψ R.x) (r := r)
    (by rw [charpoly_rep, R.chr_eq G, G.castQ_eq hr h])
    (fun i j hij => isUnit_iff_ne_zero.2 (sub_ne_zero.2 (hr.ne hij))) 0
  refine ⟨k, fun p => ?_⟩
  have := (semiconj_aeval (a := (k : Mat Z.n F)) hk.symm p).eq
  rwa [aeval_algHom_apply, aeval_diagonal, eq_comm] at this

theorem nrdQ_eq (t : TE E) : nrdQ (aeval R.x t.p) = 1 := by
  let ι : E.M →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  obtain ⟨k, hk⟩ := R.exists_diag G Z.φ (r := fun i => ι (E.rep i E.θ))
    (ι.toRingHom.injective.comp E.inj) fun i => by rw [aeval_algHom_apply, G.root', map_zero]
  have h := congrArg det (hk t.p)
  rw [det_mul, det_mul, k.2, mul_one, one_mul, det_diagonal, det_rep'] at h
  apply inj_bar
  rw [h, map_one, ← map_one ι, ← t.nrm, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [aeval_algHom_apply, t.aeval_rep]

/-- The element of `G(ℚ)`. -/
def tg (t : TE E) : Z.G := mkG (aeval R.x t.p) (R.nrdQ_eq G t)

theorem lval_tg (v : Place) (t : TE E) :
    Z.lval (Z.toLoc v (R.tg G t)) = Z.loc v (aeval R.x t.p) := rfl

theorem commute_tg (s t : TE E) : Commute (R.tg G s) (R.tg G t) :=
  Subtype.ext (Units.ext (show aeval R.x s.p * aeval R.x t.p = aeval R.x t.p * aeval R.x s.p by
    rw [← map_mul, ← map_mul, mul_comm]))

/-- The values of `t` at the roots `r`. -/
def _root_.CoverPart.TE.cmp {n : ℕ} {E : Tor n} {F : Type} [Field F] [Algebra ℚ F]
    (r : Fin n → F) (t : TE E) : Fin n → Fˣ := fun i => mkU (aeval (r i) t.p)

theorem exists_conj_tg {v : Place} (hv : ¬ Z.Ram v) {r : Fin Z.n → Kv v}
    (hr : Function.Injective r) (h : ∀ i, aeval (r i) f = 0) :
    ∃ (z : Z.Gv v) (d : TE E → Z.Gv v), ∀ t : TE E, Z.toLoc v (R.tg G t) = z * d t * z⁻¹ ∧
      mm (mdl hv) (d t) = diagonal (fun i => (t.cmp r i : Kv v)) ∧ ∏ i, t.cmp r i = 1 := by
  obtain ⟨k, hk⟩ := R.exists_diag G (restrictHom (k := ℚ) (mdl hv).ψ) hr h
  refine ⟨(mdl hv).e.symm k, fun t => ((mdl hv).e.symm k)⁻¹ * Z.toLoc v (R.tg G t) *
    (mdl hv).e.symm k, fun t => ⟨by group, ?_⟩⟩
  have h1 : mm (mdl hv) (((mdl hv).e.symm k)⁻¹ * Z.toLoc v (R.tg G t) * (mdl hv).e.symm k) =
      diagonal fun i => aeval (r i) t.p := by
    rw [map_mul, map_mul, mm_symm, show mm (mdl hv) (Z.toLoc v (R.tg G t)) =
      restrictHom (k := ℚ) (mdl hv).ψ (aeval R.x t.p) from (mdl hv).e_eq _, mul_assoc, hk,
      ← mul_assoc, ← (MulEquiv.map_inv (mdl hv).e.symm k), mm_symm, LayerPart.Dg.sl_inv_mul, one_mul]
  have h2 := mm_det (mdl hv) (((mdl hv).e.symm k)⁻¹ * Z.toLoc v (R.tg G t) * (mdl hv).e.symm k)
  rw [h1, det_diagonal] at h2
  have h3 : ∀ i, (t.cmp r i : Kv v) = aeval (r i) t.p := fun i =>
    coe_mkU (Finset.prod_ne_zero_iff.1 (h2 ▸ one_ne_zero) i (Finset.mem_univ i))
  refine ⟨by simpa only [h3] using h1, Units.ext ?_⟩
  simpa only [Units.coe_prod, h3, Units.val_one] using h2

end Rt

theorem TE.cmp_sp {n : ℕ} {E : Tor n} {v : Place} (s : Sp E.M v) (t : TE E) (i : Fin n) :
    t.cmp (fun i => s.φ (E.rep i E.θ)) i = s.u (E.rep i) t.y := by
  rw [TE.cmp, aeval_algHom_apply, t.aeval_rep, ← Sp.coe_u, mkU_coe]

variable {Z : Setup} {X : Completion Z} {q : ℕ}

/-- The ramified places. -/
def ramS {Z : Setup} (hO : OrderApi Z) : Finset Place := hO.finite_ram.toFinset

theorem mem_ramS {hO : OrderApi Z} {v : Place} : v ∈ ramS hO ↔ Z.Ram v :=
  Set.Finite.mem_toFinset _

namespace PQ

variable (P : PQ X q) [NeZero q]

/-- The symbol at `v`, zero at ramified places. -/
def cz (v : Place) : (Kv v)ˣ → (Kv v)ˣ → ZMod q := if hv : Z.Ram v then fun _ _ => 0 else P.sy hv

theorem cz_eq {v : Place} (hv : ¬ Z.Ram v) : P.cz v = P.sy hv := dif_neg hv

theorem cz_ram {v : Place} (hv : Z.Ram v) : SymZ (P.cz v) := fun _ _ => by rw [cz, dif_pos hv]

theorem sym_cz (v : Place) : Sym (P.cz v) := by
  by_cases hv : Z.Ram v
  · rw [cz, dif_pos hv]; exact sym_zero
  · rw [P.cz_eq hv]; exact P.sym hv

section
variable {E : Tor Z.n} {f : ℚ[X]} (R : Rt Z f) (G : E.Gen f)
include R G

theorem lc_roots {v : Place} (hv : ¬ Z.Ram v) {r : Fin Z.n → Kv v}
    (hr : Function.Injective r) (h : ∀ i, aeval (r i) f = 0) (s t : TE E) :
    P.lc v (Z.toLoc v (R.tg G s)) (Z.toLoc v (R.tg G t)) =
      ∑ i, P.cz v (s.cmp r i) (t.cmp r i) := by
  obtain ⟨z, d, hd⟩ := R.exists_conj_tg G hv hr h
  have hc : Commute (d s) (d t) := by
    have := (R.commute_tg G s t).map (Z.toLoc v)
    rw [(hd s).1, (hd t).1] at this
    have := this.map (MulAut.conj z⁻¹).toMonoidHom
    simpa [mul_assoc] using this
  rw [(hd s).1, (hd t).1, lc, map_mul, map_mul, map_mul, map_mul, map_inv,
    Cov.cm_conj (hc.map _), P.cz_eq hv]
  exact P.lc_diag hv (hd s).2.1 (hd s).2.2 (hd t).2.1

theorem lc_tg {v : Place} (hv : ¬ Z.Ram v) (s : Sp E.M v) (x d : E.Mˣ) :
    P.lc v (Z.toLoc v (R.tg G (TE.mk' E E.τ x))) (Z.toLoc v (R.tg G (TE.mk' E E.σ d))) =
      E.term s (P.cz v) x d := by
  rw [P.lc_roots R G hv (r := fun i => s.φ (E.rep i E.θ)) (s.φ.toRingHom.injective.comp E.inj)
    fun i => by rw [aeval_algHom_apply, G.root', map_zero]]
  simp only [TE.cmp_sp]
  exact E.sum_eq_term s (P.sym_cz v) x d

/-- The product formula on an embedded torus. -/
theorem exists_recip (hO : OrderApi Z) (hA : X.Api) (hI : Isotropic Z) :
    ∃ C : Recip E q P.cz, C.ram = ramS hO := by
  obtain ⟨l, hl, hdp⟩ := exists_loss G R.root
  let bad := hl.toFinset ∪ (finite_dvd P.lev_ne).toFinset
  obtain ⟨K, hK⟩ := MN.exists_bound (ramS hO ∪ bad)
    (fun v K => P.lev.factorization v.prime + l v ≤ K) (fun _ _ _ h H => H.trans h)
    fun _ _ => ⟨_, le_rfl⟩
  refine ⟨⟨ramS hO, bad, K + 1, Nat.succ_ne_zero _, P.sym_cz, ?_⟩, rfl⟩
  intro m _ hm x y hx hy hbad v hv hvm h0
  have deep : ∀ t : TE E, Nr m (K + 1) (t.y : E.M) → ∀ w, Abv m w →
      Z.toLoc w (R.tg G t) ∈ P.Kl w := fun t ht w hw => by
    have ht' : Sm (Place.prime w) (K + 1) (aeval E.θ (t.p - 1)) := by
      rw [map_sub, map_one, t.hy]; exact sm_prime_of ht hw
    change Dp w (P.lev.factorization (Place.prime w) : ℕ) (Z.loc w (aeval R.x t.p) - 1)
    rw [← map_one (Z.loc w), ← map_sub, ← map_one (aeval (R := ℚ) R.x), ← map_sub]
    by_cases hb : w ∈ ramS hO ∪ bad
    · exact hdp w _ _ (ht'.mono ((hK w hb).trans (Nat.le_succ _)))
    · simp only [bad, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
        not_not] at hb
      rw [Nat.factorization_eq_zero_of_not_dvd hb.2.2]
      exact hdp w 0 _ (ht'.mono (by rw [hb.2.1]; exact Nat.zero_le _))
  set s := TE.mk' E E.τ x
  set t := TE.mk' E E.σ y
  have hs := deep s ((E.stab_nr (Nat.succ_ne_zero _)).tt _ hx)
  have ht := deep t ((E.stab_nr (Nat.succ_ne_zero _)).tt _ hy)
  have hc := R.commute_tg G s t
  have hram : ∀ w, Z.Ram w → Abv m w := fun w hw => hm w (mem_ramS.2 hw)
  have hvr : ¬ Z.Ram v := fun h => hvm (hram v h)
  obtain ⟨T, hT, hT₀, hTK⟩ := P.exists_supp (g := R.tg G s) (h := R.tg G t)
    (fun w hw => ⟨hs w (hram w hw), ht w (hram w hw)⟩) {v}
  have hsum := P.sum_lc hA hI hc T hT hTK
  rw [Finset.sum_eq_single_of_mem v (hT₀ v (Finset.mem_singleton_self v) hvr),
    P.lc_tg R G hvr (sp hv)] at hsum
  · exact hsum
  intro w hw e
  by_cases hwm : Abv m w
  · exact P.lc_of_Kl (hs w hwm) (ht w hwm) (hc.map _)
  by_cases hsp : Spl ℚ E.M w
  · rw [P.lc_tg R G (hT w hw) (sp hsp)]; exact h0 w hsp e hwm
  by_cases hcase : w ∈ bad ∨ ∃ W : Pl E.M, und ℚ W = w ∧ (vl W x ≠ 1 ∨ vl W y ≠ 1)
  · obtain ⟨hH, hz⟩ := ((hbad w hcase).resolve_left hwm).resolve_left hsp
    obtain ⟨r, hr, hr'⟩ := G.exists_roots hH
    rw [P.lc_roots R G (hT w hw) hr hr']
    exact Finset.sum_eq_zero fun _ _ => hz _ _
  push Not at hcase
  obtain ⟨hwb, hcase⟩ := hcase
  simp only [bad, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
    not_not] at hwb
  have unit : ∀ t : TE E, (∀ W : Pl E.M, und ℚ W = w → vl W t.y = 1) →
      Z.toLoc w (R.tg G t) ∈ P.Kl w := fun t hu => by
    rw [P.Kl_eq hwb.2, mem_Ksub0, Rt.lval_tg]
    exact hdp w 0 t.p (by
      rw [hwb.1, t.hy]
      refine fun W hW => ?_
      rw [hu W (eq_of_abv ((abv_und W).1 hW)), pow_zero])
  exact P.lc_of_Kl (unit s ((E.stab_unit w).tt _ fun W hW => (hcase W hW).1))
    (unit t ((E.stab_unit w).tt _ fun W hW => (hcase W hW).2)) (hc.map _)

end

/-- A torus split at the places in `T`, embedded in `D`. -/
theorem exists_hasTor (hO : OrderApi Z) (hA : X.Api) (hI : Isotropic Z) (hE : Embed Z)
    (T : Finset Place) (hT : ∀ v ∈ T, v ∉ ramS hO) {k : ℕ} (hk : 0 < k) {v : Place}
    (hv : v ∈ T) (hkv : ∃ ζ : Kv v, IsPrimitiveRoot ζ k) {Q : Tor Z.n → Prop}
    (hQ : ∀ E : Tor Z.n, HasZeta k E →
      (∀ w ∈ T, E.Half w ∧ ∃ W : Pl E.M, und ℚ W = w ∧ (1 < k → (dec W).card < k)) →
      ((∃ ζ : ℝ, IsPrimitiveRoot ζ k) → ∃ w : InfinitePlace E.M, w.IsReal) → Q E) :
    HasTor Z.n (ramS hO) q P.cz v Q := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (modOf T + 1)
  have hpT : ∀ w ∈ T, w ≠ placeOf p hpp := by
    rintro w hw rfl
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (modOf_ne T)) (dvd_modOf hw)
    rw [prime_placeOf] at this; omega
  obtain ⟨f, hm, hd, hi, hinert, hroots, hR⟩ := exists_poly (n_ne Z)
    (insert (placeOf p hpp) (ramS hO)) T (Finset.insert_nonempty _ _) fun w hw h =>
      (Finset.mem_insert.1 h).elim (hpT w hw) (hT w hw)
  obtain ⟨x, hx⟩ := hE _ (hm.map _) ((deg_castP hm).trans hd) hi fun w hw =>
    irr_loc hm (hinert w (Finset.mem_insert_of_mem (mem_ramS.2 hw)))
  obtain ⟨E, G, hζ, hspl, hhalf, hreal⟩ := exists_tor (three_le' Z) hm hd hi hR hk
  exact ⟨E, hspl v (hroots v hv) hkv, hQ E hζ (fun w hw => hhalf w (hroots w hw)) hreal,
    P.exists_recip ⟨x, hx⟩ G hO hA hI⟩

theorem false' (P : PQ X q) (hO : OrderApi Z) (hA : X.Api) (hI : Isotropic Z) (hE : Embed Z)
    (hB : AbelianMP Z) : False := by
  have hq := P.prime
  have := kill_all hq P.sym_cz (ramS hO) (fun v hv => P.cz_ram (mem_ramS.1 hv))
    (fun h2 v hv hd => P.exists_hasTor hO hA hI hE {v} (by simpa using hv) hq.pos
      (Finset.mem_singleton_self v) (exists_mu hd) fun E hζ _ hr =>
        ⟨hζ, hr ⟨-1, h2 ▸ IsPrimitiveRoot.neg_one (R := ℝ) 0 (by norm_num)⟩⟩)
    (fun _ v w hv hw hd => P.exists_hasTor hO hA hI hE {v, w} (by simp [hv, hw]) hq.pos
      (v := v) (by simp) (exists_mu hd) fun E hζ hH _ => by
        obtain ⟨h1, W, hW, hc⟩ := hH w (by simp)
        exact ⟨hζ, h1, W, hW, hc hq.one_lt⟩)
    fun v hv => P.exists_hasTor hO hA hI hE {v} (by simpa using hv) one_pos
      (Finset.mem_singleton_self v) ⟨1, IsPrimitiveRoot.one⟩ fun _ _ _ _ => trivial
  obtain ⟨L⟩ := P.nonempty_lsec fun v hv => by rw [← P.cz_eq hv]; exact this v
  exact L.false hA hI hB

end PQ

/-- No nontrivial quotient of the congruence kernel is central. -/
theorem noCentral : Inputs.Contract.NoCentral := fun _ hB hE hI _ hAB X N hN hc => by
  by_contra hne
  obtain ⟨q, ⟨P⟩⟩ := exists_pq (hB.2.2.2 X).2 hN hc hne
  have := P.nz
  exact P.false' hB.1 (hB.2.2.2 X).2 hI hE hAB

end CoverPart

end
