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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CountCover.Mt.Fld
public import DegreeSixKernel.CountCover.Mt.Glue
public import DegreeSixKernel.CountCover.Mt.Dg
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The product formula on an embedded torus -/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CountCover.Mt

open WithZero Polynomial Matrix NumberField
open DegreeSixKernel KernelCore KernelCore.Ord
open KernelCore.MN (Pl vl Abv Sm Nr Spl)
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

/-- An element of `ℚ(θ)ˣ`. -/
structure UE {n : ℕ} (E : Tor n) where
  p : ℚ[X]
  p' : ℚ[X]
  y : E.Mˣ
  hy : aeval E.θ p = y
  hy' : aeval E.θ p' = (y⁻¹ : E.Mˣ)

/-- `N(x)` as an element of `ℚ(θ)ˣ`. -/
def UE.mk' {n : ℕ} (E : Tor n) (x : E.Mˣ) : UE E where
  p := (Tor.exists_poly_of_fix (E.fix_nm x)).choose
  p' := (Tor.exists_poly_of_fix (E.fix_nm x⁻¹)).choose
  y := E.nm x
  hy := (Tor.exists_poly_of_fix (E.fix_nm x)).choose_spec
  hy' := by rw [← map_inv]; exact (Tor.exists_poly_of_fix (E.fix_nm x⁻¹)).choose_spec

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
  obtain ⟨k, hk⟩ := Dg.exists_diag_of_prodX (U := ψ R.x) (r := r)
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

theorem aeval_eq_zero {p : ℚ[X]} (h : aeval E.θ p = 0) : aeval R.x p = 0 := by
  obtain ⟨r, rfl⟩ : f ∣ p := (minpoly.eq_of_irreducible_of_monic G.irr G.root G.monic).dvd.trans
    (minpoly.dvd ℚ _ h)
  rw [map_mul, R.root, zero_mul]

theorem mul_inv (u : UE E) : aeval R.x u.p * aeval R.x u.p' = 1 := by
  have := R.aeval_eq_zero G (p := u.p * u.p' - 1) (by rw [map_sub, map_mul, u.hy, u.hy']; simp)
  rwa [map_sub, map_mul, map_one, sub_eq_zero] at this

/-- The element of `Dˣ`. -/
def ug (u : UE E) : Z.Dˣ :=
  ⟨aeval R.x u.p, aeval R.x u.p', R.mul_inv G u, by
    rw [← map_mul, mul_comm, map_mul]; exact R.mul_inv G u⟩

theorem cjg_ug (u : UE E) (t : TE E) : cjg (R.ug G u) (R.tg G t) = R.tg G t :=
  cjg_fix (show aeval R.x u.p * aeval R.x t.p = aeval R.x t.p * aeval R.x u.p by
    rw [← map_mul, ← map_mul, mul_comm])

/-- Coordinates at a split place in which `ℚ(x)` is diagonal. -/
theorem exists_coord {v : Place} (M : MatModel Z v) (s : Sp E.M v) :
    ∃ z : Z.Gv v, ∀ (p : ℚ[X]) (y : E.Mˣ), aeval E.θ p = y →
      M.ψ (Z.loc v (aeval R.x p)) * mm M z =
        mm M z * diagonal fun i => (s.u (E.rep i) y : Kv v) := by
  obtain ⟨k, hk⟩ := R.exists_diag G (restrictHom (k := ℚ) M.ψ) (r := fun i => s.φ (E.rep i E.θ))
    (s.φ.toRingHom.injective.comp E.inj) fun i => by rw [aeval_algHom_apply, G.root', map_zero]
  refine ⟨M.e.symm k, fun p y hy => ?_⟩
  rw [mm_symm]
  refine (hk p).trans ?_
  congr 2
  funext i
  rw [aeval_algHom_apply, aeval_algHom_apply, hy]; rfl

end Rt

theorem csys_coord {Z : Setup} {v : Place} (M : MatModel Z v) {z g : Z.Gv v}
    {a : Fin Z.n → Kv v} (ha : M.ψ (Z.lval g) * mm M z = mm M z * diagonal a) :
    (csys M z).m g = diagonal a := by
  rw [csys_m, map_mul, map_mul, mul_assoc, mm_apply M g, M.e_eq, ha, ← mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, one_mul]

variable {Z : Setup} {X : Completion Z} {q : ℕ}

/-- The ramified places. -/
def ramS {Z : Setup} (hO : OrderApi Z) : Finset Place := hO.finite_ram.toFinset

theorem mem_ramS {hO : OrderApi Z} {v : Place} : v ∈ ramS hO ↔ Z.Ram v :=
  Set.Finite.mem_toFinset _

theorem sm_of_unit {K : Type} [Field K] [NumberField K] {v : Place} {x : K}
    (h : ∀ W : Pl K, und ℚ W = v → vl W x = 1) : Sm v.prime 0 x := fun W hW => by
  rw [h W (eq_of_abv ((abv_und W).1 hW)), pow_zero]

namespace PQ

variable (P : PQ X q) [NeZero q]

/-- The symbol at `v`, zero at ramified places. -/
def cz (v : Place) : (Kv v)ˣ → (Kv v)ˣ → ZMod q :=
  if hv : Z.Ram v then fun _ _ => 0 else P.sy (mdl hv)

theorem cz_eq {v : Place} (hv : ¬ Z.Ram v) : P.cz v = P.sy (mdl hv) := dif_neg hv

theorem cz_ram {v : Place} (hv : Z.Ram v) : SymZ (P.cz v) := fun _ _ => by rw [cz, dif_pos hv]

theorem sym_cz (v : Place) : Sym (P.cz v) := by
  by_cases hv : Z.Ram v
  · rw [cz, dif_pos hv]; exact sym_zero
  · rw [P.cz_eq hv]; exact P.sym _

theorem cz_of_LK {v : Place} (h0 : ∀ c ∈ LK X v, P.χ c = 0) : SymZ (P.cz v) := by
  by_cases hv : Z.Ram v
  · exact P.cz_ram hv
  · rw [P.cz_eq hv]; exact P.symZ_of_LK _ h0

/-- The product formula on an embedded torus. -/
theorem exists_recip {E : Tor Z.n} {f : ℚ[X]} (R : Rt Z f) (G : E.Gen f)
    (hO : OrderApi Z) (hL : LocalApi Z) (hA : X.Api) (hS : SemiAbOn Z)
    {v₀ w : Place} (hv₀ : ¬ P.Bad v₀) (hs₀ : Spl ℚ E.M v₀) (hw : ¬ Z.An w) (hw0 : ∀ c ∈ LK X w, P.χ c = 0) :
    ∃ C : Recip E q P.cz w, v₀ ∉ C.ram := by
  obtain ⟨l, hl, hdp⟩ := exists_loss G R.root
  let V : Finset Place := ((P.badS hO ∪ hl.toFinset).erase v₀).erase w
  have hV : ∀ v, v ∈ V ↔ v ≠ w ∧ v ≠ v₀ ∧ (P.Bad v ∨ l v ≠ 0) := fun v => by simp [V, mem_badS]
  have hVan : ∀ v, Z.An v → v ∈ V := fun v h => (hV v).2
    ⟨fun e => hw (e ▸ h), fun e => hv₀ (e ▸ .inl (ram_of_an' h)), .inl (.inl (ram_of_an' h))⟩
  obtain ⟨m, hm, hunif⟩ := semiAb_unif hS hVan (P.dep V) P.prime
  let K := m + V.sup l + 1
  have hK0 : K ≠ 0 := Nat.succ_ne_zero _
  have hKV : ∀ v ∈ V, m + l v ≤ K := fun v hv => by
    have := Finset.le_sup (f := l) hv; omega
  refine ⟨⟨V, fun h => ((hV w).1 h).1 rfl, fun v hv hvw => ?_, P.cz_of_LK hw0, K, hK0,
    P.sym_cz, ?_⟩, fun h => ((hV v₀).1 h).2.1 rfl⟩
  · by_cases e : v = v₀
    · exact q_zero (e ▸ hv₀)
    · exact q_zero fun h => hv ((hV v).2 ⟨hvw, e, .inl h⟩)
  intro x d hx hd hsupp v hv hvV h0
  by_cases hvw : v = w
  · subst hvw; exact E.term_of_symZ _ (P.cz_of_LK hw0) x d
  have hgood : ∀ u, u ∉ V → u ≠ w → ¬ P.Bad u := fun u hu huw h => by
    by_cases e : u = v₀
    · exact (e ▸ hv₀) h
    · exact hu ((hV u).2 ⟨huw, e, .inl h⟩)
  let a := UE.mk' E x
  let t := TE.mk' E E.σ d
  have deep : ∀ p : ℚ[X], Nr (modOf V) K (aeval E.θ p) → ∀ u ∈ V,
      Dp u m (Z.loc u (aeval R.x p) - 1) := fun p hp u hu => by
    have := hdp u m (p - 1) (by
      rw [map_sub, map_one]; exact (sm_prime_of hp (abv_modOf.2 hu)).mono (hKV u hu))
    rwa [map_sub, map_one, map_sub, map_one] at this
  have hda := deep a.p (by rw [a.hy]; exact (E.stab_nr hK0).nm hx)
  have hda' := deep a.p' (by rw [a.hy', Units.val_inv_eq_inv_val]; exact ((E.stab_nr hK0).nm hx).inv hK0)
  have hdt := deep t.p (by rw [t.hy]; exact (E.stab_nr hK0).tt _ hd)
  let S : Finset Place := ((MN.finite_not_unit x.ne_zero).union
    (MN.finite_not_unit d.ne_zero)).toFinset.image (und ℚ)
  have hSu : ∀ u ∉ S, ∀ W : Pl E.M, und ℚ W = u → vl W x = 1 ∧ vl W d = 1 := fun u hu W hW => by
    by_contra h
    exact hu (Finset.mem_image.2 ⟨W, (Set.Finite.mem_toFinset _).2 (not_and_or.1 h), hW⟩)
  have hSs : ∀ u ∈ S, u = w ∨ Spl ℚ E.M u := fun u hu => by
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hu
    exact hsupp W ((Set.Finite.mem_toFinset _).1 hW)
  let T : Finset Place := insert v₀ (insert v (insert w S))
  have hT : ∀ u ∈ T, u ≠ w → Spl ℚ E.M u := fun u hu huw => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hs₀
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hv
    · exact (hSs u ((Finset.mem_insert.1 hu).resolve_left huw)).resolve_left huw
  have hTV : ∀ u ∈ T, u ∉ V := fun u hu huV => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact ((hV u).1 huV).2.1 rfl
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hvV huV
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact ((hV u).1 huV).1 rfl
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hu
    have hab : Abv (modOf V) W := (abv_und W).2 (abv_modOf.2 huV)
    exact ((Set.Finite.mem_toFinset _).1 hW).elim (fun h => h (hx.unit hK0 hab))
      fun h => h (hd.unit hK0 hab)
  have hout : ∀ u ∉ T, u ∉ V → l u = 0 ∧ ∀ W : Pl E.M, und ℚ W = u → vl W x = 1 ∧ vl W d = 1 :=
    fun u hu huV => by
      simp only [T, Finset.mem_insert, not_or] at hu
      refine ⟨by_contra fun h => huV ((hV u).2 ⟨hu.2.2.1, hu.1, .inr h⟩), hSu u hu.2.2.2⟩
  have unit : ∀ u, l u = 0 → ∀ (p : ℚ[X]) (y : E.Mˣ), aeval E.θ p = y →
      (∀ W : Pl E.M, und ℚ W = u → vl W y = 1) → Dp u 0 (Z.loc u (aeval R.x p)) :=
    fun u hu p y hy h => hdp u 0 p (by rw [hu, hy]; exact sm_of_unit h)
  have hα : ∀ u ∉ T, OU (R.ug G a) u := fun u hu => by
    by_cases huV : u ∈ V
    · have k : ∀ y : Z.Dv u, Dp u m (y - 1) → Dp u 0 y := fun y h => by
        simpa using (h.mono (Int.natCast_nonneg m)).add dp_one
      exact ⟨k _ (hda u huV), k _ (hda' u huV)⟩
    obtain ⟨hl0, hxu⟩ := hout u hu huV
    have := (E.stab_unit u).nm (x := x) fun W hW => (hxu W hW).1
    exact ⟨unit u hl0 _ _ a.hy this, unit u hl0 _ _ a.hy' fun W hW => by
      rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one]; exact this W hW⟩
  let c : Place → ZMod q := fun u => if h : Spl ℚ E.M u then E.term (sp h) (P.cz u) x d else 0
  have hc : ∀ u (h : Spl ℚ E.M u), c u = E.term (sp h) (P.cz u) x d := fun u h => dif_pos h
  have hsum := P.sum_shf hL hA (V := V) hm hunif
    (R.ug G a) T (fun u hu => ⟨hTV u hu, by
      by_cases e : u = w
      exacts [e ▸ hw, not_an (not_ram (hgood u (hTV u hu) e))]⟩)
    (fun u hu h => by_contra fun huV => hgood u huV (fun e => hu (e ▸ by simp [T])) h) hα
    (R.tg G t) (R.cjg_ug G a t) (fun u hu => hdt u hu)
    (fun u hu huV => mem_Ksub0.2 (unit u (hout u hu huV).1 _ _ t.hy
      ((E.stab_unit u).tt _ fun W hW => ((hout u hu huV).2 W hW).2))) c fun u hu => by
    by_cases e : u = w
    · subst e
      obtain ⟨s, hs⟩ := P.exists_split hL hw hw0
      obtain ⟨s', hs', hs0⟩ := P.exists_dsec_of_split (R.ug G a) hs
      refine ⟨s', hs', ?_⟩
      have : c u = 0 := by
        simp only [c]; split_ifs
        exacts [E.term_of_symZ _ (P.cz_of_LK hw0) x d, rfl]
      rw [this]
      exact hs0 _ (by rw [cjv_toLoc, R.cjg_ug])
    have hsp := hT u hu e
    have hr := not_ram (hgood u (hTV u hu) e)
    obtain ⟨z, hz⟩ := R.exists_coord G (mdl hr) (sp hsp)
    obtain ⟨s, hs⟩ := P.exists_dsec (R.ug G a) (mdl hr)
    refine ⟨s, hs, ?_⟩
    rw [hc u hsp, P.cz_eq hr, ← E.sum_eq_term _ (P.sym _)]
    refine P.shf_diag (R.ug G a) hL (not_an hr) (mdl hr) (hz _ _ a.hy) hs
      (csys_coord _ (hz _ _ t.hy)) ?_
    have := congrArg (Units.map ((sp hsp).φ : E.M →* Kv u)) (E.prod_tt E.σ d)
    rwa [map_prod, map_one] at this
  rw [Finset.sum_eq_single_of_mem v (by simp [T]) fun u hu e => ?_, hc v hv] at hsum
  · exact hsum
  by_cases hsp : Spl ℚ E.M u
  · rw [hc u hsp]; exact h0 u hsp e (hTV u hu)
  · exact dif_neg hsp

end PQ

end CountCover.Mt

end
end
